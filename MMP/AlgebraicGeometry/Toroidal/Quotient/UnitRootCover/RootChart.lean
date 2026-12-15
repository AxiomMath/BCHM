module
public import MMP.AlgebraicGeometry.Toroidal.Quotient.UnitRootCover.TorusRootEtale
public import MMP.AlgebraicGeometry.Toroidal.SncBase.BaseChartExistsAux

/-!
# Extracting roots of the unit base coordinates

Let `k` be a field, `N` a natural number invertible in `k` and `m` a natural number. Let `V` be an
affine open of a `k`-scheme `B` with functions `u_1, …, u_r`, let `J ⊆ {1, …, r}`, `I` its
complement, `V' = V ∖ ⋃_{j ∈ J} V(u_j)` and `u_I = (u_i)_{i ∈ I} : V' → 𝔸^I`. Let `θ : ℕ^r → P` be
a homomorphism of commutative monoids with `θᵍᵖ` injective, and let `e_1, …, e_r` be the standard
basis of `ℕ^r`. Inside `Q = P^gp ⊗ ℚ` put `Θ_J = θᵍᵖ(ℤ^J)`, `(1/N)Θ_J = {x : N x ∈ Θ_J}` and
`P' = P + (1/N)Θ_J`. If `P° ⊆ Q` is a submonoid containing every `θ(e_i)`, `i ∈ I`, such that
`(p, t) ↦ p + t` is a bijection `P° × (1/N)Θ_J → P'`, and `θ° : ℕ^I → P°` is the restriction of
`θ`, then there is an étale morphism `β : V ×_{𝔸^r} Spec k[P'] × 𝔸^m ⟶ V' ×_{𝔸^I} Spec k[P°] × 𝔸^m`
commuting with the projections to `V`, with `β^* χ^q = χ^q` for `q ∈ P°` and `β^* z_l = z_l` for
the coordinates `z_l` of `𝔸^m`.

Indeed `k[P'] = k[P°] ⊗ k[(1/N)Θ_J]`, and `β` is the base change of the étale morphism
`Spec k[(1/N)Θ_J] → Spec k[Θ_J]` of tori along the morphism from the target of `β` to
`Spec k[Θ_J]` given by `χ^{θ(e_j)} ↦ u_j`.

## Main results

* `exists_etale_pullback_addSubmonoid_sup_of_bijOn`: the étale morphism `β`.

## Implementation notes

* `Q = P^gp ⊗ ℚ` is `ℚ ⊗[ℤ] Algebra.GrothendieckAddGroup P`, and `P` maps to it by
  `p ↦ 1 ⊗ₜ of p`. `(1/N)Θ_J` is the additive subgroup `Θ_J.comap (N • ·)`, and
  `P' = P + (1/N)Θ_J` is the supremum of the image of `P` and `(1/N)Θ_J` as additive submonoids
  of `Q` (in a commutative monoid it is the set of sums). The structure map `ℕ^r → P'` is `θ`
  followed by `P → P'`.
* `J` is a set of indices in `ULift (Fin r)` and `I = {i // i ∉ J}`; `ℕ^I` is `I →₀ ℕ`.
  The open `V'` is `V ⊓ ⨅_{j ∈ J} D(u_j)`, and `u_I : V' → 𝔸^I` is given by the restrictions of
  the `u_i`, `i ∈ I`. The models are written as in
  `IsBaseChart.exists_etale_roof_toroidalModel_of_isAddUnit`.
* `β^* χ^q = χ^q` for all `q ∈ P°` is stated as the equality of morphisms
  `β ≫ ϖ° = ϖ' ≫ Spec(k[P°] → k[P'])` to `Spec k[P°]`, where `ϖ°` and `ϖ'` are the projections
  of the target and the source of `β` to `Spec k[P°]` and `Spec k[P']`; this is equivalent
  because the `χ^q` generate `k[P°]`. The inclusion `P° ≤ P'` follows from the bijectivity
  hypothesis (take `t = 0`), so it is quantified over.
* Abramovich and Karu work over `ℂ` with `(V, u)` a base chart, `P` and `P°` toric, `θ(e_j)` a
  unit of `P` for `j ∈ J`, and `N ≥ 1`. None of the base-chart conditions, neither toricity, and
  not the unit condition are used: each `θ(e_j)`, `j ∈ J`, lies in the group `(1/N)Θ_J ⊆ P'`, so
  it is a unit of `P'` anyway. The only condition on `k` and `N` is that `N` is invertible in `k`,
  which makes the root extraction `Spec k[(1/N)Θ_J] → Spec k[Θ_J]` étale.
* The proof identifies `V ×_{𝔸^r} Spec k[P']` with the pullback over `V'` (the functions `u_j`,
  `j ∈ J`, are units there, because `θ(e_j)` is invertible in `P'`), writes both pullbacks as
  spectra of tensor products `A ⊗_{k[ℕ^r]} k[P']` and `A ⊗_{k[ℕ^I]} k[P°]` with `A = 𝒪(V')`, and
  shows that the first is the base change of the second along `k[ℤ^J] → k[(1/N)Θ_J]`.

## References

* [D. Abramovich, K. Karu, *Weak semistable reduction in characteristic 0*]
-/

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry
open scoped TensorProduct

universe u

namespace MMP

namespace DropUnitsRootChart

section Tensor

open AddMonoidAlgebra

section tensor

variable {R A B C : Type*} [CommRing R] [CommRing A] [CommRing B] [CommRing C]
  [Algebra R A] [Algebra R B]

/-- The universal property of `A ⊗[R] B` for ring homomorphisms that agree on `R`. -/
private noncomputable def tensorLift (f : A →+* C) (g : B →+* C)
    (h : f.comp (algebraMap R A) = g.comp (algebraMap R B)) : A ⊗[R] B →+* C :=
  letI : Algebra R C := (f.comp (algebraMap R A)).toAlgebra
  (Algebra.TensorProduct.lift (R := R) (S := R) ⟨f, fun r => rfl⟩
    ⟨g, fun r => (RingHom.congr_fun h r).symm⟩ (fun _ _ => Commute.all _ _)).toRingHom

private theorem tensorLift_tmul (f : A →+* C) (g : B →+* C)
    (h : f.comp (algebraMap R A) = g.comp (algebraMap R B)) (a : A) (b : B) :
    tensorLift f g h (a ⊗ₜ[R] b) = f a * g b := by
  simp [tensorLift]

private theorem tensor_ringHom_ext {f g : A ⊗[R] B →+* C}
    (h1 : ∀ a, f (a ⊗ₜ[R] 1) = g (a ⊗ₜ[R] 1)) (h2 : ∀ b, f (1 ⊗ₜ[R] b) = g (1 ⊗ₜ[R] b)) :
    f = g := by
  refine RingHom.ext fun x => ?_
  induction x using TensorProduct.induction_on with
  | zero => simp
  | tmul a b =>
    have : a ⊗ₜ[R] b = (a ⊗ₜ[R] (1 : B)) * (1 ⊗ₜ[R] b) := by simp
    rw [this, map_mul, map_mul, h1, h2]
  | add x y hx hy => simp [map_add, hx, hy]

end tensor

section gen

variable {k : Type u} [CommRing k] {C : Type*} [CommRing C]

private theorem ringHom_ext_nat_gen {ι : Type*} {f g : AddMonoidAlgebra k (ι →₀ ℕ) →+* C}
    (h0 : ∀ c : k, f (single 0 c) = g (single 0 c))
    (h : ∀ i, f (single (Finsupp.single i 1) 1) = g (single (Finsupp.single i 1) 1)) :
    f = g := by
  refine AddMonoidAlgebra.ringHom_ext h0 (fun n => ?_)
  induction n using Finsupp.induction_linear with
  | zero =>
    have : (single (0 : ι →₀ ℕ) (1 : k)) = 1 := rfl
    rw [this, map_one, map_one]
  | add a b ha hb =>
    have : (single (a + b) (1 : k)) = single a 1 * single b 1 := by
      rw [single_mul_single, mul_one]
    rw [this, map_mul, map_mul, ha, hb]
  | single i y =>
    induction y with
    | zero =>
      have : (single (Finsupp.single i 0 : ι →₀ ℕ) (1 : k)) = 1 := by
        rw [Finsupp.single_zero]; rfl
      rw [this, map_one, map_one]
    | succ y ih =>
      have : (single (Finsupp.single i (y + 1) : ι →₀ ℕ) (1 : k)) =
          single (Finsupp.single i y) 1 * single (Finsupp.single i 1) 1 := by
        rw [single_mul_single, mul_one, ← Finsupp.single_add]
      rw [this, map_mul, map_mul, ih, h]

private theorem ringHom_ext_int_gen {ι : Type*} {f g : AddMonoidAlgebra k (ι →₀ ℤ) →+* C}
    (h0 : ∀ c : k, f (single 0 c) = g (single 0 c))
    (h : ∀ i, f (single (Finsupp.single i 1) 1) = g (single (Finsupp.single i 1) 1)) :
    f = g := by
  refine AddMonoidAlgebra.ringHom_ext h0 (fun n => ?_)
  induction n using Finsupp.induction_linear with
  | zero =>
    have : (single (0 : ι →₀ ℤ) (1 : k)) = 1 := rfl
    rw [this, map_one, map_one]
  | add a b ha hb =>
    have : (single (a + b) (1 : k)) = single a 1 * single b 1 := by
      rw [single_mul_single, mul_one]
    rw [this, map_mul, map_mul, ha, hb]
  | single i y =>
    have hneg : f (single (Finsupp.single i (-1) : ι →₀ ℤ) 1) =
        g (single (Finsupp.single i (-1) : ι →₀ ℤ) 1) := by
      have h1 : (single (Finsupp.single i (-1) : ι →₀ ℤ) (1 : k)) *
          single (Finsupp.single i 1 : ι →₀ ℤ) 1 = 1 := by
        rw [single_mul_single, mul_one, ← Finsupp.single_add]; simp; rfl
      have h2 := congrArg f h1
      have h3 := congrArg g h1
      rw [map_mul, map_one] at h2 h3
      rw [h i] at h2
      linear_combination (g (single (Finsupp.single i (-1) : ι →₀ ℤ) 1)) * h2 -
        (f (single (Finsupp.single i (-1) : ι →₀ ℤ) 1)) * h3
    induction y using Int.induction_on with
    | zero =>
      have : (single (Finsupp.single i 0 : ι →₀ ℤ) (1 : k)) = 1 := by
        rw [Finsupp.single_zero]; rfl
      rw [this, map_one, map_one]
    | succ y ih =>
      have : (single (Finsupp.single i ((y : ℤ) + 1) : ι →₀ ℤ) (1 : k)) =
          single (Finsupp.single i (y : ℤ) : ι →₀ ℤ) 1 * single (Finsupp.single i 1 : ι →₀ ℤ) 1 := by
        rw [single_mul_single, mul_one, ← Finsupp.single_add]
      rw [this, map_mul, map_mul, ih, h]
    | pred y ih =>
      have : (single (Finsupp.single i (-(y : ℤ) - 1) : ι →₀ ℤ) (1 : k)) =
          single (Finsupp.single i (-(y : ℤ)) : ι →₀ ℤ) 1 *
            single (Finsupp.single i (-1) : ι →₀ ℤ) 1 := by
        rw [single_mul_single, mul_one, ← Finsupp.single_add]; congr 2
      rw [this, map_mul, map_mul, ih, hneg]

end gen

section aux

variable {k : Type u} [CommRing k]

private theorem algebraMap_single_zero {N X : Type*} [AddCommMonoid N] [CommRing X] [Algebra k X]
    [Algebra (AddMonoidAlgebra k N) X] [IsScalarTower k (AddMonoidAlgebra k N) X] (c : k) :
    algebraMap (AddMonoidAlgebra k N) X (single 0 c) = algebraMap k X c := by
  rw [IsScalarTower.algebraMap_apply k (AddMonoidAlgebra k N) X c]
  congr 1

private theorem isScalarTower_of_mapDomain {N M : Type*} [AddCommMonoid N] [AddCommMonoid M]
    (θ : N →+ M)
    [Algebra (AddMonoidAlgebra k N) (AddMonoidAlgebra k M)]
    (h : algebraMap (AddMonoidAlgebra k N) (AddMonoidAlgebra k M) = mapDomainRingHom k θ) :
    IsScalarTower k (AddMonoidAlgebra k N) (AddMonoidAlgebra k M) :=
  IsScalarTower.of_algebraMap_eq fun c => by
    rw [h]
    change (single 0 c : AddMonoidAlgebra k M) = mapDomainRingHom k θ (single 0 c)
    simp

private theorem tmul_single_zero_eq {A : Type*} [CommRing A] [Algebra k A] {N M : Type*}
    [AddCommMonoid N] [AddCommMonoid M]
    [Algebra (AddMonoidAlgebra k N) A] [IsScalarTower k (AddMonoidAlgebra k N) A]
    [Algebra (AddMonoidAlgebra k N) (AddMonoidAlgebra k M)]
    [IsScalarTower k (AddMonoidAlgebra k N) (AddMonoidAlgebra k M)] (c : k) :
    (1 : A) ⊗ₜ[AddMonoidAlgebra k N] (single (0 : M) c : AddMonoidAlgebra k M) =
      (algebraMap k A c) ⊗ₜ[AddMonoidAlgebra k N] (1 : AddMonoidAlgebra k M) := by
  have h1 := algebraMap_single_zero (k := k) (N := N) (X := AddMonoidAlgebra k M) c
  have h2 := algebraMap_single_zero (k := k) (N := N) (X := A) c
  have h3 := Algebra.TensorProduct.tmul_one_eq_one_tmul (R := AddMonoidAlgebra k N) (A := A)
    (B := AddMonoidAlgebra k M) (single 0 c)
  rw [h1, h2] at h3
  rw [h3]
  congr 1

private theorem tower_of_C {k : Type u} {A : Type*} {N : Type*} [CommRing k] [CommRing A]
    [Algebra k A] [AddCommMonoid N] [Algebra (AddMonoidAlgebra k N) A]
    (hC : ∀ c : k, algebraMap (AddMonoidAlgebra k N) A (single 0 c) = algebraMap k A c) :
    IsScalarTower k (AddMonoidAlgebra k N) A :=
  IsScalarTower.of_algebraMap_eq fun c => (hC c).symm

end aux

section Main

variable {k : Type u} [CommRing k] {ι : Type u} (J : Set ι)
variable {A : Type u} [CommRing A] [Algebra k A]
variable {P₀ M T₀ : Type u} [AddCommMonoid P₀] [AddCommMonoid M] [AddCommGroup T₀]

local notation "Rι" => AddMonoidAlgebra k (ι →₀ ℕ)
local notation "RI" => AddMonoidAlgebra k ({i // i ∉ J} →₀ ℕ)
local notation "RJ" => AddMonoidAlgebra k (J →₀ ℤ)
local notation "kP" => AddMonoidAlgebra k P₀
local notation "kM" => AddMonoidAlgebra k M
local notation "kT" => AddMonoidAlgebra k T₀

/-- The comparison ring homomorphism `A ⊗_{k[ℕ^I]} k[P°] → A ⊗_{k[ℕ^ι]} k[P°ᵒ × T]`: it is étale
when the `u_j`, `j ∈ J`, are units, since it is the base change of `k[ℤ^J] → k[T]`. -/
private theorem etale_tensor_aux
    [Algebra Rι A] [IsScalarTower k Rι A] [Algebra RI A] [IsScalarTower k RI A]
    (u : ι → A) (hu : ∀ j ∈ J, IsUnit (u j))
    (hAι : ∀ i, algebraMap Rι A (single (Finsupp.single i 1) 1) = u i)
    (hAI : ∀ i : {i // i ∉ J}, algebraMap RI A (single (Finsupp.single i 1) 1) = u i.1)
    (e : P₀ × T₀ ≃+ M)
    (θ₀ : ({i // i ∉ J} →₀ ℕ) →+ P₀) (θ' : (ι →₀ ℕ) →+ M) (ρ : (J →₀ ℤ) →+ T₀)
    (hθI : ∀ i : {i // i ∉ J}, θ' (Finsupp.single i.1 1) = e (θ₀ (Finsupp.single i 1), 0))
    (hθJ : ∀ j : J, θ' (Finsupp.single j.1 1) = e (0, ρ (Finsupp.single j 1)))
    (hρ : (mapDomainRingHom k ρ).Etale)
    [Algebra Rι kM] (hσι : algebraMap Rι kM = mapDomainRingHom k θ')
    [Algebra RI kP] (hσI : algebraMap RI kP = mapDomainRingHom k θ₀) :
    ∃ ψ : (A ⊗[RI] kP) →+* (A ⊗[Rι] kM), ψ.Etale ∧
      ψ.comp Algebra.TensorProduct.includeLeftRingHom = Algebra.TensorProduct.includeLeftRingHom ∧
      ψ.comp (Algebra.TensorProduct.includeRight : kP →ₐ[RI] A ⊗[RI] kP).toRingHom =
        (Algebra.TensorProduct.includeRight : kM →ₐ[Rι] A ⊗[Rι] kM).toRingHom.comp
          (mapDomainRingHom k (e.toAddMonoidHom.comp (AddMonoidHom.inl P₀ T₀))) := by
  classical
  haveI : IsScalarTower k Rι kM := isScalarTower_of_mapDomain θ' hσι
  haveI : IsScalarTower k RI kP := isScalarTower_of_mapDomain θ₀ hσI
  let uJ : J → Aˣ := fun j => (hu j.1 j.2).unit
  let ν : Multiplicative (J →₀ ℤ) →* A := (Units.coeHom A).comp (AddMonoidHom.toMultiplicative
      (Finsupp.liftAddHom fun j : J => zmultiplesHom (Additive Aˣ) (Additive.ofMul (uJ j))))
  let κA : RJ →ₐ[k] A := AddMonoidAlgebra.lift k A (J →₀ ℤ) ν
  have hκ : ∀ j : J, κA (single (Finsupp.single j 1) 1) = u j.1 := by
    intro j
    simp only [κA, AddMonoidAlgebra.lift_single, one_smul]
    change ((Additive.toMul ((Finsupp.liftAddHom fun j : J => zmultiplesHom (Additive Aˣ)
      (Additive.ofMul (uJ j))) (Finsupp.single j 1)) : Aˣ) : A) = _
    rw [Finsupp.liftAddHom_apply_single]
    simp [uJ]
  have hκ0 : ∀ c : k, κA (single 0 c) = algebraMap k A c := by
    intro c
    simp only [κA, AddMonoidAlgebra.lift_single, map_one, Algebra.algebraMap_eq_smul_one]
    rfl
  letI algLS : Algebra RJ (A ⊗[RI] kP) :=
    ((Algebra.TensorProduct.includeLeftRingHom : A →+* A ⊗[RI] kP).comp κA.toRingHom).toAlgebra
  letI algLT : Algebra RJ kT := (mapDomainRingHom k ρ).toAlgebra
  haveI : Algebra.Etale RJ kT := RingHom.etale_algebraMap.mp hρ
  have hLS0 : ∀ c : k, algebraMap RJ (A ⊗[RI] kP) (single 0 c) = algebraMap k A c ⊗ₜ 1 := by
    intro c
    change (algebraMap A (A ⊗[RI] kP)) (κA (single 0 c)) = _
    rw [hκ0]; rfl
  have hLT0 : ∀ c : k, algebraMap RJ kT (single 0 c) = single 0 c := by
    intro c
    change mapDomainRingHom k ρ (single 0 c) = _
    simp
  have hLS1 : ∀ j : J, algebraMap RJ (A ⊗[RI] kP) (single (Finsupp.single j 1) 1) =
      u j.1 ⊗ₜ 1 := by
    intro j
    change (algebraMap A (A ⊗[RI] kP)) (κA (single (Finsupp.single j 1) 1)) = _
    rw [hκ]; rfl
  have hLT1 : ∀ j : J, algebraMap RJ kT (single (Finsupp.single j 1) 1) =
      single (ρ (Finsupp.single j 1)) 1 := by
    intro j
    change mapDomainRingHom k ρ (single _ 1) = _
    simp
  let aX : A →+* (A ⊗[Rι] kM) := Algebra.TensorProduct.includeLeftRingHom
  let mX : kM →+* (A ⊗[Rι] kM) :=
    (Algebra.TensorProduct.includeRight : kM →ₐ[Rι] A ⊗[Rι] kM).toRingHom
  let incl1 : kP →+* kM := mapDomainRingHom k (e.toAddMonoidHom.comp (AddMonoidHom.inl P₀ T₀))
  let incl2 : kT →+* kM := mapDomainRingHom k (e.toAddMonoidHom.comp (AddMonoidHom.inr P₀ T₀))
  have haX : ∀ a, aX a = a ⊗ₜ 1 := fun a => rfl
  have hmX : ∀ b, mX b = 1 ⊗ₜ b := fun b => rfl
  have hincl1 : ∀ p c, incl1 (single p c) = single (e (p, 0)) c := by
    intro p c; simp [incl1]
  have hincl2 : ∀ t c, incl2 (single t c) = single (e (0, t)) c := by
    intro t c; simp [incl2]
  have hX : aX.comp (algebraMap Rι A) = mX.comp (algebraMap Rι kM) :=
    RingHom.ext Algebra.TensorProduct.tmul_one_eq_one_tmul
  have hkey : ∀ i, aX (u i) = mX (single (θ' (Finsupp.single i 1)) 1) := fun i => by
    have := RingHom.congr_fun hX (single (Finsupp.single i 1) 1)
    simp only [RingHom.comp_apply, hAι, hσι] at this
    rw [this]
    simp
  have hS : aX.comp (algebraMap RI A) = (mX.comp incl1).comp (algebraMap RI kP) := by
    refine ringHom_ext_nat_gen (fun c => ?_) (fun i => ?_)
    · have h1 : algebraMap RI kP (single 0 c) = single 0 c := by rw [hσI]; simp
      simp only [RingHom.comp_apply]
      rw [algebraMap_single_zero c, h1, hincl1, haX, hmX]
      simp only [Prod.mk_zero_zero, map_zero]
      exact (tmul_single_zero_eq c).symm
    · simp only [RingHom.comp_apply, hAI, hσI]
      simp only [mapDomainRingHom_apply, mapDomain_single, hincl1, ← hθI, hkey]
  let fS : (A ⊗[RI] kP) →+* (A ⊗[Rι] kM) := tensorLift aX (mX.comp incl1) hS
  have hfS : ∀ a b, fS (a ⊗ₜ b) = aX a * mX (incl1 b) := fun a b => tensorLift_tmul _ _ _ a b
  let fT : kT →+* (A ⊗[Rι] kM) := mX.comp incl2
  have hFL : fS.comp (algebraMap RJ (A ⊗[RI] kP)) = fT.comp (algebraMap RJ kT) := by
    refine ringHom_ext_int_gen (fun c => ?_) (fun j => ?_)
    · simp only [RingHom.comp_apply]
      rw [hLT0, hLS0, hfS]
      simp only [map_one, mul_one, fT, RingHom.comp_apply, hincl2, Prod.mk_zero_zero, map_zero]
      rw [hmX, haX]
      exact (tmul_single_zero_eq (A := A) (N := ι →₀ ℕ) (M := M) c).symm
    · simp only [RingHom.comp_apply]
      rw [hLT1, hLS1, hfS]
      simp only [map_one, mul_one, fT, RingHom.comp_apply, hincl2, ← hθJ j, hkey]
  let F : ((A ⊗[RI] kP) ⊗[RJ] kT) →+* (A ⊗[Rι] kM) := tensorLift fS fT hFL
  have hFa : ∀ s, F (s ⊗ₜ 1) = fS s := fun s => by
    rw [show F (s ⊗ₜ 1) = fS s * fT 1 from tensorLift_tmul _ _ _ s 1, map_one, mul_one]
  have hFt : ∀ t, F (1 ⊗ₜ t) = fT t := fun t => by
    rw [show F (1 ⊗ₜ t) = fS 1 * fT t from tensorLift_tmul _ _ _ 1 t, map_one, one_mul]
  let iS : kP →+* ((A ⊗[RI] kP) ⊗[RJ] kT) :=
    (algebraMap (A ⊗[RI] kP) ((A ⊗[RI] kP) ⊗[RJ] kT)).comp
      (Algebra.TensorProduct.includeRight : kP →ₐ[RI] A ⊗[RI] kP).toRingHom
  let iT : kT →+* ((A ⊗[RI] kP) ⊗[RJ] kT) :=
    (Algebra.TensorProduct.includeRight : kT →ₐ[RJ] (A ⊗[RI] kP) ⊗[RJ] kT).toRingHom
  have hiS : ∀ b, iS b = (1 ⊗ₜ[RI] b) ⊗ₜ[RJ] (1 : kT) := fun b => rfl
  have hiT : ∀ t, iT t = (1 : A ⊗[RI] kP) ⊗ₜ[RJ] t := fun t => rfl
  have hS_add : ∀ a b : P₀, (single (a + b) (1 : k) : kP) = single a 1 * single b 1 := fun a b => by
    rw [single_mul_single, mul_one]
  have hT_add : ∀ a b : T₀, (single (a + b) (1 : k) : kT) = single a 1 * single b 1 := fun a b => by
    rw [single_mul_single, mul_one]
  let χ : Multiplicative M →* ((A ⊗[RI] kP) ⊗[RJ] kT) :=
    { toFun := fun m => iS (single (e.symm m.toAdd).1 1) * iT (single (e.symm m.toAdd).2 1)
      map_one' := by
        simp only [toAdd_one, map_zero, Prod.fst_zero, Prod.snd_zero]
        rw [show (single (0 : P₀) (1 : k) : kP) = 1 from rfl,
          show (single (0 : T₀) (1 : k) : kT) = 1 from rfl, map_one, map_one, mul_one]
      map_mul' := fun x y => by
        simp only [toAdd_mul, map_add, Prod.fst_add, Prod.snd_add, hS_add, hT_add, map_mul]
        ring }
  have hχ : ∀ m : M, χ (Multiplicative.ofAdd m) =
      iS (single (e.symm m).1 1) * iT (single (e.symm m).2 1) := fun m => rfl
  have hχ0 : χ (Multiplicative.ofAdd (0 : M)) = 1 := map_one χ
  have hχJ : ∀ j : J, χ (Multiplicative.ofAdd (θ' (Finsupp.single j.1 1))) =
      iT (single (ρ (Finsupp.single j 1)) 1) := by
    intro j
    rw [hχ, hθJ j]
    simp only [AddEquiv.symm_apply_apply]
    rw [show (single (0 : P₀) (1 : k) : kP) = 1 from rfl, map_one, one_mul]
  have hχI : ∀ i : {i // i ∉ J}, χ (Multiplicative.ofAdd (θ' (Finsupp.single i.1 1))) =
      iS (single (θ₀ (Finsupp.single i 1)) 1) := by
    intro i
    rw [hχ, hθI i]
    simp only [AddEquiv.symm_apply_apply]
    rw [show (single (0 : T₀) (1 : k) : kT) = 1 from rfl, map_one, mul_one]
  let gA : A →+* ((A ⊗[RI] kP) ⊗[RJ] kT) :=
    (algebraMap (A ⊗[RI] kP) ((A ⊗[RI] kP) ⊗[RJ] kT)).comp
      Algebra.TensorProduct.includeLeftRingHom
  have hgA : ∀ a, gA a = (a ⊗ₜ[RI] (1 : kP)) ⊗ₜ[RJ] (1 : kT) := fun a => rfl
  let gM : kM →+* ((A ⊗[RI] kP) ⊗[RJ] kT) :=
    AddMonoidAlgebra.liftNCRingHom (gA.comp (algebraMap k A)) χ (fun _ _ => Commute.all _ _)
  have hgM : ∀ m c, gM (single m c) = gA (algebraMap k A c) * χ (Multiplicative.ofAdd m) :=
    fun m c => liftNCRingHom_single _ _ _ m c
  have hGJ : ∀ j : J, gA (u j.1) = iT (single (ρ (Finsupp.single j 1)) 1) := by
    intro j
    calc gA (u j.1) = (algebraMap RJ (A ⊗[RI] kP) (single (Finsupp.single j 1) 1)) ⊗ₜ[RJ] 1 := by
          rw [hLS1]; rfl
      _ = 1 ⊗ₜ[RJ] algebraMap RJ kT (single (Finsupp.single j 1) 1) :=
          Algebra.TensorProduct.tmul_one_eq_one_tmul _
      _ = _ := by rw [hLT1]; rfl
  have hGI : ∀ i : {i // i ∉ J}, gA (u i.1) = iS (single (θ₀ (Finsupp.single i 1)) 1) := by
    intro i
    have h := Algebra.TensorProduct.tmul_one_eq_one_tmul (R := RI) (A := A) (B := kP)
      (single (Finsupp.single i 1) 1)
    rw [hAI, hσI] at h
    rw [hgA, h, hiS]
    simp
  have hG : gA.comp (algebraMap Rι A) = gM.comp (algebraMap Rι kM) := by
    refine ringHom_ext_nat_gen (fun c => ?_) (fun i => ?_)
    · have h1 : algebraMap Rι kM (single 0 c) = single 0 c := by rw [hσι]; simp
      simp only [RingHom.comp_apply]
      rw [algebraMap_single_zero c, h1, hgM, hχ0, mul_one]
    · simp only [RingHom.comp_apply, hAι, hσι, mapDomainRingHom_apply, mapDomain_single, hgM,
        map_one, one_mul]
      by_cases hi : i ∈ J
      · exact (hGJ ⟨i, hi⟩).trans (hχJ ⟨i, hi⟩).symm
      · exact (hGI ⟨i, hi⟩).trans (hχI ⟨i, hi⟩).symm
  let G : (A ⊗[Rι] kM) →+* ((A ⊗[RI] kP) ⊗[RJ] kT) := tensorLift gA gM hG
  have hGaF : ∀ a, G (aX a) = gA a := fun a => by
    rw [show G (aX a) = gA a * gM 1 from tensorLift_tmul _ _ _ a 1, map_one, mul_one]
  have hGmF : ∀ b, G (mX b) = gM b := fun b => by
    rw [show G (mX b) = gA 1 * gM b from tensorLift_tmul _ _ _ 1 b, map_one, one_mul]
  have hFiS : ∀ b, F (iS b) = mX (incl1 b) := fun b => by
    rw [hiS, hFa, hfS, map_one, one_mul]
  have hFiT : ∀ t, F (iT t) = mX (incl2 t) := fun t => by
    rw [hiT, hFt]; rfl
  have hdec : ∀ m : M, e ((e.symm m).1, 0) + e (0, (e.symm m).2) = m := by
    intro m; rw [← map_add]; simp
  have hFχ : ∀ m : M, F (χ (Multiplicative.ofAdd m)) = mX (single m 1) := by
    intro m
    rw [hχ, map_mul, hFiS, hFiT, ← map_mul, hincl1, hincl2, single_mul_single, mul_one, hdec]
  have hFG : F.comp G = RingHom.id _ := by
    have ha : ∀ a, F (G (aX a)) = aX a := fun a => by
      rw [hGaF, hgA, hFa, hfS]
      simp only [map_one, mul_one]
    refine tensor_ringHom_ext (fun a => ?_) (fun b => ?_)
    · exact ha a
    · have hb : (F.comp G).comp mX = mX := by
        refine AddMonoidAlgebra.ringHom_ext (fun c => ?_) (fun m => ?_)
        · have : mX (single 0 c) = aX (algebraMap k A c) := by
            rw [hmX, haX]
            exact tmul_single_zero_eq (A := A) (N := ι →₀ ℕ) (M := M) c
          show F (G (mX (single 0 c))) = mX (single 0 c)
          rw [this]; exact ha _
        · show F (G (mX (single m 1))) = mX (single m 1)
          rw [hGmF, hgM]
          simp only [map_one, one_mul]
          exact hFχ m
      exact RingHom.congr_fun hb b
  have hGF : G.comp F = RingHom.id _ := by
    have hGfS : G.comp fS = algebraMap (A ⊗[RI] kP) ((A ⊗[RI] kP) ⊗[RJ] kT) := by
      refine tensor_ringHom_ext (fun a => ?_) (fun b => ?_)
      · show G (fS (a ⊗ₜ 1)) = _
        rw [hfS]
        simp only [map_one, mul_one]
        rw [hGaF]; rfl
      · have hb : (G.comp mX).comp incl1 = iS := by
          refine AddMonoidAlgebra.ringHom_ext (fun c => ?_) (fun p => ?_)
          · show G (mX (incl1 (single 0 c))) = iS (single 0 c)
            rw [hincl1]
            simp only [Prod.mk_zero_zero, map_zero]
            rw [hGmF, hgM, hχ0, mul_one, hiS, tmul_single_zero_eq (A := A) (N := {i // i ∉ J} →₀ ℕ)
              (M := P₀) c]
            rfl
          · show G (mX (incl1 (single p 1))) = iS (single p 1)
            rw [hincl1, hGmF, hgM, hχ]
            simp only [AddEquiv.symm_apply_apply, map_one, one_mul]
            rw [show (single (0 : T₀) (1 : k) : kT) = 1 from rfl, map_one, mul_one]
        show G (fS (1 ⊗ₜ b)) = _
        rw [hfS, map_one, one_mul]
        exact RingHom.congr_fun hb b
    have ht : (G.comp mX).comp incl2 = iT := by
      refine AddMonoidAlgebra.ringHom_ext (fun c => ?_) (fun t => ?_)
      · show G (mX (incl2 (single 0 c))) = iT (single 0 c)
        rw [hincl2]
        simp only [Prod.mk_zero_zero, map_zero]
        rw [hGmF, hgM, hχ0, mul_one]
        calc gA (algebraMap k A c)
            = (algebraMap RJ (A ⊗[RI] kP) (single 0 c)) ⊗ₜ[RJ] 1 := by rw [hLS0]; rfl
          _ = 1 ⊗ₜ[RJ] algebraMap RJ kT (single 0 c) :=
              Algebra.TensorProduct.tmul_one_eq_one_tmul _
          _ = iT (single 0 c) := by rw [hLT0]; rfl
      · show G (mX (incl2 (single t 1))) = iT (single t 1)
        rw [hincl2, hGmF, hgM, hχ]
        simp only [AddEquiv.symm_apply_apply, map_one, one_mul]
        rw [show (single (0 : P₀) (1 : k) : kP) = 1 from rfl, map_one, one_mul]
    refine tensor_ringHom_ext (fun s => ?_) (fun t => ?_)
    · show G (F (s ⊗ₜ 1)) = s ⊗ₜ 1
      rw [hFa]; exact RingHom.congr_fun hGfS s
    · show G (F (1 ⊗ₜ t)) = 1 ⊗ₜ t
      rw [hFt]; exact RingHom.congr_fun ht t
  let eF : ((A ⊗[RI] kP) ⊗[RJ] kT) ≃+* (A ⊗[Rι] kM) := RingEquiv.ofRingHom F G hFG hGF
  refine ⟨F.comp (algebraMap (A ⊗[RI] kP) ((A ⊗[RI] kP) ⊗[RJ] kT)), ?_, ?_, ?_⟩
  · have hE : (algebraMap (A ⊗[RI] kP) ((A ⊗[RI] kP) ⊗[RJ] kT)).Etale :=
      RingHom.etale_algebraMap.mpr inferInstance
    exact (RingHom.Etale.respectsIso).1 _ eF hE
  · refine RingHom.ext fun a => ?_
    show F ((a ⊗ₜ 1) ⊗ₜ 1) = a ⊗ₜ 1
    rw [hFa, hfS]
    simp only [map_one, mul_one]; rfl
  · refine RingHom.ext fun b => ?_
    show F ((1 ⊗ₜ b) ⊗ₜ 1) = 1 ⊗ₜ incl1 b
    rw [hFa, hfS]
    simp only [map_one, one_mul]; rfl

end Main

end Tensor

section Torus

open AddMonoidAlgebra

private theorem tmul_one_eq_zero_torsion {G : Type*} [AddCommGroup G] (x : G)
    (h : (1 : ℚ) ⊗ₜ[ℤ] x = 0) : ∃ m : ℕ, m ≠ 0 ∧ m • x = 0 := by
  have hb : IsBaseChange ℚ (TensorProduct.mk ℤ ℚ G 1) := TensorProduct.isBaseChange ℤ G ℚ
  haveI : IsLocalizedModule (nonZeroDivisors ℤ) (TensorProduct.mk ℤ ℚ G 1) :=
    (isLocalizedModule_iff_isBaseChange (nonZeroDivisors ℤ) ℚ _).mpr hb
  obtain ⟨⟨s, hs⟩, hsx⟩ := (IsLocalizedModule.eq_zero_iff (nonZeroDivisors ℤ)
    (TensorProduct.mk ℤ ℚ G 1)).mp h
  refine ⟨s.natAbs, by simpa using nonZeroDivisors.ne_zero hs, ?_⟩
  have hsx' : s • x = 0 := hsx
  have h2 : (s.natAbs : ℤ) • x = 0 := by
    rcases Int.natAbs_eq s with h1 | h1
    · rw [← h1]; exact hsx'
    · have : (s.natAbs : ℤ) = -s := by omega
      rw [this, neg_smul, hsx', neg_zero]
  simpa [natCast_zsmul] using h2

private theorem gp_lift_of {M A : Type*} [AddCommMonoid M] [AddCommGroup A] (f : M →+ A) (m : M) :
    Algebra.GrothendieckAddGroup.lift f (Algebra.GrothendieckAddGroup.of m) = f m := by
  have := Algebra.GrothendieckAddGroup.lift.symm_apply_apply f
  rw [Algebra.GrothendieckAddGroup.lift_symm_apply] at this
  exact DFunLike.congr_fun this m

/-- The map `ℤ^J → P^gp ⊗ ℚ`, `e_j ↦ θᵍᵖ(e_j)`, is injective when `θᵍᵖ` is. -/
private theorem injective_liftAddHom_tmul {P : Type*} [AddCommMonoid P] {ι : Type*}
    (θ : (ι →₀ ℕ) →+ P)
    (hθ : Function.Injective (Algebra.GrothendieckAddGroup.lift
      ((Algebra.GrothendieckAddGroup.of (M := P)).comp θ))) (J : Set ι) :
    Function.Injective (Finsupp.liftAddHom fun j : J => zmultiplesHom
      (ℚ ⊗[ℤ] Algebra.GrothendieckAddGroup P)
      ((TensorProduct.mk ℤ ℚ (Algebra.GrothendieckAddGroup P) 1).toAddMonoidHom
        (Algebra.GrothendieckAddGroup.of (θ (Finsupp.single j.1 1))))) := by
  classical
  let G := Algebra.GrothendieckAddGroup P
  let Gι := Algebra.GrothendieckAddGroup (ι →₀ ℕ)
  let Ψ : (J →₀ ℤ) →+ G := Finsupp.liftAddHom fun j : J => zmultiplesHom G
    (Algebra.GrothendieckAddGroup.of (θ (Finsupp.single j.1 1)))
  let π : Gι →+ (ι →₀ ℤ) := Algebra.GrothendieckAddGroup.lift
    (Finsupp.mapRange.addMonoidHom (Nat.castAddMonoidHom ℤ))
  let E : (J →₀ ℤ) →+ Gι := Finsupp.liftAddHom fun j : J => zmultiplesHom Gι
    (Algebra.GrothendieckAddGroup.of (Finsupp.single j.1 1))
  have hπ : ∀ x, π (Algebra.GrothendieckAddGroup.of x) =
      Finsupp.mapRange.addMonoidHom (Nat.castAddMonoidHom ℤ) x := fun x => gp_lift_of _ x
  have hθl : ∀ x, (Algebra.GrothendieckAddGroup.lift
      ((Algebra.GrothendieckAddGroup.of (M := P)).comp θ) : Gι →+ G)
      (Algebra.GrothendieckAddGroup.of x) = Algebra.GrothendieckAddGroup.of (θ x) :=
    fun x => gp_lift_of _ x
  have hΨ : Ψ = (Algebra.GrothendieckAddGroup.lift ((Algebra.GrothendieckAddGroup.of (M := P)).comp θ)
      : Gι →+ G).comp E := by
    refine Finsupp.addHom_ext fun j z => ?_
    simp only [Ψ, E, Finsupp.liftAddHom_apply_single, zmultiplesHom_apply, AddMonoidHom.comp_apply,
      map_zsmul]
    rw [hθl]
  have hπE : π.comp E = Finsupp.mapDomain.addMonoidHom (Subtype.val : J → ι) := by
    refine Finsupp.addHom_ext fun j z => ?_
    simp only [E, Finsupp.liftAddHom_apply_single, zmultiplesHom_apply, AddMonoidHom.comp_apply,
      map_zsmul, Finsupp.mapDomain.addMonoidHom_apply, Finsupp.mapDomain_single]
    rw [hπ]
    simp
  have hE : Function.Injective E := by
    have : Function.Injective (π ∘ E) := by
      rw [← AddMonoidHom.coe_comp, hπE]; exact Finsupp.mapDomain_injective Subtype.val_injective
    exact Function.Injective.of_comp this
  have hΨi : Function.Injective Ψ := by
    rw [hΨ]; exact hθ.comp hE
  have hΦ : (Finsupp.liftAddHom fun j : J => zmultiplesHom
      (ℚ ⊗[ℤ] Algebra.GrothendieckAddGroup P)
      ((TensorProduct.mk ℤ ℚ (Algebra.GrothendieckAddGroup P) 1).toAddMonoidHom
        (Algebra.GrothendieckAddGroup.of (θ (Finsupp.single j.1 1))))) =
      (TensorProduct.mk ℤ ℚ G 1).toAddMonoidHom.comp Ψ := by
    refine Finsupp.addHom_ext fun j z => ?_
    simp only [Ψ, Finsupp.liftAddHom_apply_single, zmultiplesHom_apply, AddMonoidHom.comp_apply,
      map_zsmul]
    rfl
  rw [hΦ, injective_iff_map_eq_zero]
  intro n hn
  have h1 : (1 : ℚ) ⊗ₜ[ℤ] (Ψ n) = 0 := hn
  obtain ⟨m, hm0, hm⟩ := tmul_one_eq_zero_torsion _ h1
  have h2 : Ψ (m • n) = Ψ 0 := by rw [map_nsmul, map_zero]; exact hm
  have h3 := hΨi h2
  rcases smul_eq_zero.mp h3 with h | h
  · exact absurd h hm0
  · exact h

/-- Extracting `N`-th roots in the lattice spanned by `g`: the inclusion `Θ ⊆ (1/N)Θ` of the
span `Θ` of an independent family `g` in a `ℚ`-vector space induces an étale morphism of tori. -/
private theorem exists_etale_torus {k : Type u} [CommRing k] {N : ℕ} (hN0 : N ≠ 0)
    (hN : IsUnit (N : k))
    {Q : Type u} [AddCommGroup Q] [Module ℚ Q] {J : Type u} [Finite J] (g : J → Q)
    (hΦ : Function.Injective (Finsupp.liftAddHom fun j => zmultiplesHom Q (g j)))
    (T : AddSubgroup Q) (hT : ∀ t, t ∈ T ↔ N • t ∈ AddSubgroup.closure (Set.range g)) :
    ∃ ρ : (J →₀ ℤ) →+ T, (∀ j, (ρ (Finsupp.single j 1) : Q) = g j) ∧
      (mapDomainRingHom k ρ).Etale := by
  classical
  let Φ : (J →₀ ℤ) →+ Q := Finsupp.liftAddHom fun j => zmultiplesHom Q (g j)
  have hΦ1 : ∀ j, Φ (Finsupp.single j 1) = g j := fun j => by simp [Φ]
  have hrange : Φ.range = AddSubgroup.closure (Set.range g) := by
    apply le_antisymm
    · rintro _ ⟨n, rfl⟩
      induction n using Finsupp.induction_linear with
      | zero => simp
      | add a b ha hb => rw [map_add]; exact add_mem ha hb
      | single j z =>
        have : Φ (Finsupp.single j z) = z • g j := by simp [Φ]
        rw [this]
        have hgj : g j ∈ AddSubgroup.closure (Set.range g) := AddSubgroup.subset_closure ⟨j, rfl⟩
        exact zsmul_mem hgj z
    · rw [AddSubgroup.closure_le]; rintro _ ⟨j, rfl⟩; exact ⟨Finsupp.single j 1, hΦ1 j⟩
  have hle : ∀ n, Φ n ∈ T := fun n => by
    refine (hT _).mpr ?_
    rw [← hrange]
    exact nsmul_mem (show Φ n ∈ Φ.range from ⟨n, rfl⟩) N
  let ρ : (J →₀ ℤ) →+ T := Φ.codRestrict T hle
  have hρ : ∀ n, ((ρ n : T) : Q) = Φ n := fun n => rfl
  have hρinj : Function.Injective ρ := fun a b h => hΦ (congrArg Subtype.val h)
  have hNmem : ∀ t : T, N • (t : Q) ∈ Φ.range := fun t => by
    rw [hrange]; exact (hT _).mp t.2
  have hNB : ∀ t : T, N • t ∈ ρ.range := by
    intro t
    obtain ⟨n, hn⟩ := hNmem t
    exact ⟨n, Subtype.ext (by simpa [hρ] using hn)⟩
  have hNq : ((N : ℚ)) ≠ 0 := by exact_mod_cast hN0
  have hfin : Finite (T ⧸ ρ.range) := by
    have hmem : ∀ n, ((N : ℚ)⁻¹ • Φ n) ∈ T := by
      intro n
      rw [hT, ← Nat.cast_smul_eq_nsmul ℚ, smul_smul, mul_inv_cancel₀ hNq, one_smul, ← hrange]
      exact ⟨n, rfl⟩
    let R2 : (J →₀ ℤ) →+ T :=
      { toFun := fun n => ⟨(N : ℚ)⁻¹ • Φ n, hmem n⟩
        map_zero' := by ext; simp
        map_add' := fun a b => by ext; simp [smul_add] }
    have hR2ρ : ∀ n, R2 (N • n) = ρ n := by
      intro n
      apply Subtype.ext
      show ((N : ℚ)⁻¹ • Φ (N • n) : Q) = Φ n
      rw [map_nsmul, ← Nat.cast_smul_eq_nsmul ℚ, smul_smul, inv_mul_cancel₀ hNq, one_smul]
    haveI : AddGroup.FG (J →₀ ℤ) := Module.Finite.iff_addGroup_fg.mp inferInstance
    haveI := AddSubgroup.finiteIndex_range_nsmulAddMonoidHom_of_fg (J →₀ ℤ) hN0
    let L : ((J →₀ ℤ) ⧸ (nsmulAddMonoidHom (α := J →₀ ℤ) N).range) →+ (T ⧸ ρ.range) :=
      QuotientAddGroup.lift (nsmulAddMonoidHom (α := J →₀ ℤ) N).range
        ((QuotientAddGroup.mk' ρ.range).comp R2) (by
          rintro _ ⟨n, rfl⟩
          show QuotientAddGroup.mk (R2 (N • n)) = 0
          rw [hR2ρ, QuotientAddGroup.eq_zero_iff]
          exact ⟨n, rfl⟩)
    refine Finite.of_surjective L ?_
    intro q
    obtain ⟨t, rfl⟩ := QuotientAddGroup.mk_surjective q
    obtain ⟨n, hn⟩ := hNmem t
    refine ⟨QuotientAddGroup.mk n, ?_⟩
    show QuotientAddGroup.mk (R2 n) = QuotientAddGroup.mk t
    congr 1
    apply Subtype.ext
    show ((N : ℚ)⁻¹ • Φ n : Q) = (t : Q)
    rw [hn, ← Nat.cast_smul_eq_nsmul ℚ, smul_smul, inv_mul_cancel₀ hNq, one_smul]
  refine ⟨ρ, fun j => by rw [hρ, hΦ1], ?_⟩
  have h := MMP.etale_SpecMap_mapDomainRingHom (k := k) ρ hρinj hfin N hN hNB
  exact (HasRingHomProperty.Spec_iff (P := @Etale)).mp h

end Torus

section Geometry

open AddMonoidAlgebra TopologicalSpace

private theorem mem_iInf_prop {X : Type*} [TopologicalSpace X] {p : Prop} (s : Opens X) (x : X) :
    x ∈ (⨅ (_ : p), s) ↔ (p → x ∈ s) := by
  by_cases hp : p <;> simp [hp]

private theorem mem_V' {B : Scheme.{u}} (V : B.Opens) {ι : Type u} [Finite ι] (u : ι → Γ(B, V))
    (J : Set ι) (x : B) :
    x ∈ (V ⊓ ⨅ (j : ι) (_ : j ∈ J), B.basicOpen (u j)) ↔
      x ∈ V ∧ ∀ j ∈ J, x ∈ B.basicOpen (u j) := by
  rw [← SetLike.mem_coe, Opens.coe_inf, Opens.coe_iInf]
  simp only [Set.mem_inter_iff, SetLike.mem_coe, Set.mem_iInter, mem_iInf_prop]

private theorem basicOpen_prod_eq {B : Scheme.{u}} (V : B.Opens) {ι : Type u} (u : ι → Γ(B, V))
    (S : Finset ι) :
    B.basicOpen (∏ j ∈ S, u j) = V ⊓ ⨅ j ∈ S, B.basicOpen (u j) := by
  classical
  induction S using Finset.induction_on with
  | empty => simp [Scheme.basicOpen_of_isUnit B isUnit_one]
  | insert a S ha ih =>
    rw [Finset.prod_insert ha, Scheme.basicOpen_mul, ih, Finset.iInf_insert]
    exact inf_left_comm _ _ _

private theorem V'_eq_basicOpen {B : Scheme.{u}} (V : B.Opens) {ι : Type u} [Finite ι]
    (u : ι → Γ(B, V)) (J : Set ι) :
    (V ⊓ ⨅ (j : ι) (_ : j ∈ J), B.basicOpen (u j)) =
      B.basicOpen (∏ j ∈ (Set.toFinite J).toFinset, u j) := by
  rw [basicOpen_prod_eq]
  congr 1
  refine iInf_congr fun j => ?_
  by_cases hj : j ∈ J <;> simp [hj]

private theorem isAffineOpen_V' {B : Scheme.{u}} {V : B.Opens} (hV : IsAffineOpen V)
    {ι : Type u} [Finite ι] (u : ι → Γ(B, V)) (J : Set ι) :
    IsAffineOpen (V ⊓ ⨅ (j : ι) (_ : j ∈ J), B.basicOpen (u j)) := by
  rw [V'_eq_basicOpen]
  exact hV.basicOpen _

/-- The pullback of the structure morphism of an affine scheme `W` along `Spec` of a ring
homomorphism is `Spec` of a tensor product. -/
private theorem pb_iso_exists {R T : Type u} [CommRing R] [CommRing T] (W : Scheme.{u}) [IsAffine W]
    [Algebra R Γ(W, ⊤)] [Algebra R T] (a : W ⟶ Spec (.of R))
    (ha : a = W.toSpecΓ ≫ Spec.map (CommRingCat.ofHom (algebraMap R Γ(W, ⊤))))
    (c : Spec (.of T) ⟶ Spec (.of R)) (hc : c = Spec.map (CommRingCat.ofHom (algebraMap R T))) :
    ∃ i : pullback a c ≅ Spec (CommRingCat.of (Γ(W, ⊤) ⊗[R] T)),
      i.hom ≫ Spec.map (CommRingCat.ofHom Algebra.TensorProduct.includeLeftRingHom) =
        pullback.fst _ _ ≫ W.toSpecΓ ∧
      i.hom ≫ Spec.map (CommRingCat.ofHom
        (Algebra.TensorProduct.includeRight : T →ₐ[R] Γ(W, ⊤) ⊗[R] T).toRingHom) =
        pullback.snd _ _ := by
  subst ha hc
  let f := Spec.map (CommRingCat.ofHom (algebraMap R Γ(W, ⊤)))
  let g := Spec.map (CommRingCat.ofHom (algebraMap R T))
  let i₀ : pullback (W.toSpecΓ ≫ f) g ⟶ pullback f g :=
    pullback.map _ _ _ _ W.toSpecΓ (𝟙 _) (𝟙 _) (by simp) (by simp)
  haveI : IsIso i₀ := inferInstance
  refine ⟨asIso i₀ ≪≫ pullbackSpecIso R Γ(W, ⊤) T, ?_, ?_⟩
  · rw [Iso.trans_hom, Category.assoc, pullbackSpecIso_hom_fst]
    exact pullback.lift_fst _ _ _
  · rw [Iso.trans_hom, Category.assoc]
    refine (congrArg (fun x => (asIso i₀).hom ≫ x) (pullbackSpecIso_hom_snd R Γ(W, ⊤) T)).trans ?_
    simp only [asIso_hom, i₀, pullback.map]
    exact pullback.lift_snd _ _ _

/-- The morphism `W ⟶ 𝔸^σ` given by sections `s i` over `W ⊆ B`. -/
private noncomputable def aMor {k : Type u} [Field k] {B : Scheme.{u}} (sB : B ⟶ Spec (.of k))
    (W : B.Opens) {σ : Type u} (s : σ → Γ(B, W)) :
    W.toScheme ⟶ Spec (.of (AddMonoidAlgebra k (σ →₀ ℕ))) :=
  W.toScheme.toSpecΓ ≫ Spec.map (CommRingCat.ofHom
    (MvPolynomial.eval₂Hom ((Scheme.ΓSpecIso (.of k)).inv ≫ (W.ι ≫ sB).appTop).hom
      fun i : σ ↦ W.topIso.inv (s i)) :
      CommRingCat.of (AddMonoidAlgebra k (σ →₀ ℕ)) ⟶ Γ(W.toScheme, ⊤))

private theorem homOfLE_comp_aMor {k : Type u} [Field k] {B : Scheme.{u}}
    (sB : B ⟶ Spec (.of k))
    {W W' : B.Opens} (hle : W' ≤ W) {σ : Type u} (s : σ → Γ(B, W)) :
    B.homOfLE hle ≫ aMor sB W s =
      aMor sB W' (fun i => B.presheaf.map (homOfLE hle).op (s i)) := by
  unfold aMor
  rw [← Category.assoc, Scheme.toSpecΓ_naturality, Category.assoc]
  congr 1
  erw [← Spec.map_comp]
  congr 1
  have hcomp : (W.ι ≫ sB).appTop ≫ (B.homOfLE hle).appTop = (W'.ι ≫ sB).appTop := by
    rw [← Scheme.Hom.comp_appTop, ← Category.assoc, Scheme.homOfLE_ι]
  refine CommRingCat.hom_ext ?_
  refine MvPolynomial.ringHom_ext (fun c => ?_) (fun i => ?_)
  · change (B.homOfLE hle).appTop.hom (MvPolynomial.eval₂Hom _ _ (MvPolynomial.C c)) =
      MvPolynomial.eval₂Hom _ _ (MvPolynomial.C c)
    rw [MvPolynomial.eval₂Hom_C, MvPolynomial.eval₂Hom_C]
    rw [← hcomp]
    rfl
  · change (B.homOfLE hle).appTop.hom (MvPolynomial.eval₂Hom _ _ (MvPolynomial.X i)) =
      MvPolynomial.eval₂Hom _ _ (MvPolynomial.X i)
    rw [MvPolynomial.eval₂Hom_X', MvPolynomial.eval₂Hom_X']
    exact Helpers_lem_tsr_snc_chart_exists.appTop_homOfLE_topIso_inv W W' hle (s i)

private theorem appTop_specMap_inv {R S : Type u} [CommRing R] [CommRing S] (φ : R →+* S)
    (x : R) :
    (Spec.map (CommRingCat.ofHom φ)).appTop ((Scheme.ΓSpecIso (.of R)).inv x) =
      (Scheme.ΓSpecIso (.of S)).inv (φ x) := by
  have := Scheme.ΓSpecIso_inv_naturality (CommRingCat.ofHom φ)
  exact (congrArg (fun g => g.hom x) this).symm

private theorem appTop_aMor_X {k : Type u} [Field k] {B : Scheme.{u}} (sB : B ⟶ Spec (.of k))
    (W : B.Opens) {σ : Type u} (s : σ → Γ(B, W)) (j : σ) :
    (aMor sB W s).appTop ((Scheme.ΓSpecIso (.of (AddMonoidAlgebra k (σ →₀ ℕ)))).inv
      (MvPolynomial.X j)) = W.topIso.inv (s j) := by
  unfold aMor
  rw [Scheme.Hom.comp_appTop, CommRingCat.comp_apply]
  erw [appTop_specMap_inv]
  rw [Scheme.toSpecΓ_appTop]
  erw [← CommRingCat.comp_apply, Iso.inv_hom_id, CommRingCat.id_apply]
  exact MvPolynomial.eval₂Hom_X' _ _ _

private theorem isUnit_fst_appTop {k : Type u} [Field k] {B : Scheme.{u}}
    (sB : B ⟶ Spec (.of k))
    {V : B.Opens} {ι : Type u} (u : ι → Γ(B, V)) {M : Type u} [AddCommMonoid M]
    (θ' : (ι →₀ ℕ) →+ M) (X : Scheme.{u}) (f : X ⟶ V.toScheme)
    (g : X ⟶ Spec (.of (AddMonoidAlgebra k M)))
    (h : f ≫ aMor sB V u =
      g ≫ Spec.map (CommRingCat.ofHom (AddMonoidAlgebra.mapDomainRingHom k θ')))
    (j : ι) (hj : IsUnit (AddMonoidAlgebra.single (θ' (Finsupp.single j 1)) (1 : k))) :
    IsUnit (f.appTop (V.topIso.inv (u j))) := by
  have h1 := appTop_aMor_X sB V u j
  have h2 := congrArg (fun q => q.appTop ((Scheme.ΓSpecIso
    (.of (AddMonoidAlgebra k (ι →₀ ℕ)))).inv (MvPolynomial.X j))) h
  simp only [Scheme.Hom.comp_appTop, CommRingCat.comp_apply] at h2
  rw [h1] at h2
  rw [h2]
  erw [appTop_specMap_inv]
  have h3 : (AddMonoidAlgebra.mapDomainRingHom k θ') (MvPolynomial.X j : MvPolynomial ι k) =
      AddMonoidAlgebra.single (θ' (Finsupp.single j 1)) (1 : k) := by
    simp [MvPolynomial.X, MvPolynomial.monomial]
  rw [h3]
  exact (hj.map ((Scheme.ΓSpecIso (.of (AddMonoidAlgebra k M))).inv.hom)).map (g.appTop.hom)

private theorem mem_basicOpen_topIso_inv {B : Scheme.{u}} (V : B.Opens) (f : Γ(B, V))
    (x : V.toScheme) :
    x ∈ V.toScheme.basicOpen (V.topIso.inv.hom f) ↔ x.1 ∈ B.basicOpen f := by
  have := Helpers_lem_tzn1_base_chart_exists.mem_zeroLocus_iff_of_mem V f x
  simp only [Scheme.mem_zeroLocus_iff, Set.mem_singleton_iff, forall_eq] at this
  exact (not_iff_not.mp this).symm

private theorem range_subset_V' {B : Scheme.{u}} (V : B.Opens) {ι : Type u} [Finite ι]
    (u : ι → Γ(B, V)) (J : Set ι) (V' : B.Opens)
    (hV' : V' = V ⊓ ⨅ (j : ι) (_ : j ∈ J), B.basicOpen (u j))
    {X : Scheme.{u}} (f : X ⟶ V.toScheme)
    (hunit : ∀ j ∈ J, IsUnit (f.appTop (V.topIso.inv (u j)))) :
    Set.range ⇑(f ≫ V.ι) ⊆ Set.range ⇑V'.ι := by
  rintro _ ⟨x, rfl⟩
  rw [Scheme.Opens.range_ι]
  show (f ≫ V.ι) x ∈ V'
  rw [hV', mem_V']
  refine ⟨(f x).2, fun j hj => ?_⟩
  have hmem : f x ∈ V.toScheme.basicOpen (V.topIso.inv (u j)) := by
    have := Scheme.preimage_basicOpen_top f (V.topIso.inv (u j))
    rw [Scheme.basicOpen_of_isUnit X (hunit j hj)] at this
    have hx : x ∈ f ⁻¹ᵁ V.toScheme.basicOpen (V.topIso.inv (u j)) := by rw [this]; trivial
    exact hx
  exact (mem_basicOpen_topIso_inv V (u j) (f x)).mp hmem

private theorem isUnit_res_of_le_basicOpen {B : Scheme.{u}} {V V' : B.Opens} (hle : V' ≤ V)
    (f : Γ(B, V)) (hle2 : V' ≤ B.basicOpen f) :
    IsUnit (B.presheaf.map (homOfLE hle).op f) := by
  have h1 := RingedSpace.isUnit_res_basicOpen B.toRingedSpace f
  have h2 := h1.map (B.presheaf.map (homOfLE hle2).op).hom
  have key : B.presheaf.map (homOfLE hle).op f =
      (B.presheaf.map (homOfLE hle2).op).hom
        ((B.presheaf.map (homOfLE (B.basicOpen_le f)).op).hom f) := by
    change _ = (B.presheaf.map (homOfLE (B.basicOpen_le f)).op ≫
      B.presheaf.map (homOfLE hle2).op) f
    rw [← B.presheaf.map_comp]
    rfl
  rw [key]
  exact h2

/-- There is an étale morphism `V ×_{𝔸^ι} Spec k[P'] ⟶ V' ×_{𝔸^I} Spec k[P°]` compatible with the
projections to `V` and to `Spec k[P°]`. -/
private theorem exists_etale_pullback_comparison {k : Type u} [Field k] {B : Scheme.{u}}
    (sB : B ⟶ Spec (.of k)) {V : B.Opens} (hVaff : IsAffineOpen V) {ι : Type u} [Finite ι]
    (u : ι → Γ(B, V)) (J : Set ι)
    (V' : B.Opens) (hV' : V' = V ⊓ ⨅ (j : ι) (_ : j ∈ J), B.basicOpen (u j)) (hle : V' ≤ V)
    {P₀ M T₀ : Type u} [AddCommMonoid P₀] [AddCommMonoid M] [AddCommGroup T₀]
    (e : P₀ × T₀ ≃+ M)
    (θ₀ : ({i // i ∉ J} →₀ ℕ) →+ P₀) (θ' : (ι →₀ ℕ) →+ M) (ρ : (J →₀ ℤ) →+ T₀)
    (hθI : ∀ i : {i // i ∉ J}, θ' (Finsupp.single i.1 1) = e (θ₀ (Finsupp.single i 1), 0))
    (hθJ : ∀ j : J, θ' (Finsupp.single j.1 1) = e (0, ρ (Finsupp.single j 1)))
    (hρ : (mapDomainRingHom k ρ).Etale) :
    ∃ β₀ : pullback (aMor sB V u) (Spec.map (CommRingCat.ofHom (mapDomainRingHom k θ'))) ⟶
        pullback (aMor sB V' (fun i : {i // i ∉ J} =>
          B.presheaf.map (homOfLE hle).op (u i.1)))
          (Spec.map (CommRingCat.ofHom (mapDomainRingHom k θ₀))),
      Etale β₀ ∧ β₀ ≫ pullback.fst _ _ ≫ V'.ι = pullback.fst _ _ ≫ V.ι ∧
      β₀ ≫ pullback.snd _ _ = pullback.snd _ _ ≫ Spec.map (CommRingCat.ofHom
        (mapDomainRingHom k (e.toAddMonoidHom.comp (AddMonoidHom.inl P₀ T₀)))) := by
  classical
  haveI : IsAffine V'.toScheme := by
    have : IsAffineOpen V' := by rw [hV']; exact isAffineOpen_V' hVaff u J
    exact this
  let u'' : ι → Γ(B, V') := fun i => B.presheaf.map (homOfLE hle).op (u i)
  let u' : ι → Γ(V'.toScheme, ⊤) := fun i => V'.topIso.inv (u'' i)
  have hu'' : ∀ j ∈ J, IsUnit (u'' j) := by
    intro j hj
    have hle2 : V' ≤ B.basicOpen (u j) := fun x hx => by
      have := (mem_V' V u J x).mp (hV' ▸ hx)
      exact this.2 j hj
    exact isUnit_res_of_le_basicOpen hle (u j) hle2
  have hu' : ∀ j ∈ J, IsUnit (u' j) := fun j hj => (hu'' j hj).map V'.topIso.inv.hom
  let ψk : k →+* Γ(V'.toScheme, ⊤) := ((Scheme.ΓSpecIso (.of k)).inv ≫ (V'.ι ≫ sB).appTop).hom
  letI algk : Algebra k Γ(V'.toScheme, ⊤) := ψk.toAlgebra
  let φι : AddMonoidAlgebra k (ι →₀ ℕ) →+* Γ(V'.toScheme, ⊤) := MvPolynomial.eval₂Hom ψk u'
  let φI : AddMonoidAlgebra k ({i // i ∉ J} →₀ ℕ) →+* Γ(V'.toScheme, ⊤) :=
    MvPolynomial.eval₂Hom ψk (fun i => u' i.1)
  letI algι : Algebra (AddMonoidAlgebra k (ι →₀ ℕ)) Γ(V'.toScheme, ⊤) := φι.toAlgebra
  letI algI : Algebra (AddMonoidAlgebra k ({i // i ∉ J} →₀ ℕ)) Γ(V'.toScheme, ⊤) :=
    φI.toAlgebra
  haveI : IsScalarTower k (AddMonoidAlgebra k (ι →₀ ℕ)) Γ(V'.toScheme, ⊤) :=
    tower_of_C (fun c => MvPolynomial.eval₂Hom_C ψk u' c)
  haveI : IsScalarTower k (AddMonoidAlgebra k ({i // i ∉ J} →₀ ℕ)) Γ(V'.toScheme, ⊤) :=
    tower_of_C (fun c => MvPolynomial.eval₂Hom_C ψk (fun i : {i // i ∉ J} => u' i.1) c)
  letI algM : Algebra (AddMonoidAlgebra k (ι →₀ ℕ)) (AddMonoidAlgebra k M) :=
    (mapDomainRingHom k θ').toAlgebra
  letI algP : Algebra (AddMonoidAlgebra k ({i // i ∉ J} →₀ ℕ)) (AddMonoidAlgebra k P₀) :=
    (mapDomainRingHom k θ₀).toAlgebra
  obtain ⟨ψ, hψet, hψl, hψr⟩ := etale_tensor_aux J (A := Γ(V'.toScheme, ⊤)) u' hu'
    (fun i => MvPolynomial.eval₂Hom_X' ψk u' i)
    (fun i => MvPolynomial.eval₂Hom_X' ψk (fun i : {i // i ∉ J} => u' i.1) i)
    e θ₀ θ' ρ hθI hθJ hρ rfl rfl
  obtain ⟨iX, hX1, hX2⟩ := @pb_iso_exists (AddMonoidAlgebra k (ι →₀ ℕ))
    (AddMonoidAlgebra k M) _ _ V'.toScheme _ algι algM (aMor sB V' u'') rfl
    (Spec.map (CommRingCat.ofHom (mapDomainRingHom k θ'))) rfl
  obtain ⟨iY, hY1, hY2⟩ := @pb_iso_exists (AddMonoidAlgebra k ({i // i ∉ J} →₀ ℕ))
    (AddMonoidAlgebra k P₀) _ _ V'.toScheme _ algI algP
    (aMor sB V' (fun i : {i // i ∉ J} => u'' i.1)) rfl
    (Spec.map (CommRingCat.ofHom (mapDomainRingHom k θ₀))) rfl
  haveI : IsIso V'.toScheme.toSpecΓ := inferInstance
  have hψL := congrArg CommRingCat.ofHom hψl
  have hψR := congrArg CommRingCat.ofHom hψr
  let β₁ := iX.hom ≫ Spec.map (CommRingCat.ofHom ψ) ≫ iY.inv
  have hβ1fst : β₁ ≫ pullback.fst _ _ = pullback.fst _ _ := by
    refine (cancel_mono (V'.toScheme.toSpecΓ)).mp ?_
    rw [Category.assoc, ← hY1, ← hX1]
    simp only [β₁, Category.assoc, Iso.inv_hom_id_assoc]
    rw [← Spec.map_comp]
    exact congrArg (fun q => iX.hom ≫ Spec.map q) hψL
  have hβ1snd : β₁ ≫ pullback.snd _ _ = pullback.snd _ _ ≫ Spec.map (CommRingCat.ofHom
      (mapDomainRingHom k (e.toAddMonoidHom.comp (AddMonoidHom.inl P₀ T₀)))) := by
    rw [← hY2, ← hX2]
    simp only [β₁, Category.assoc, Iso.inv_hom_id_assoc]
    rw [← Spec.map_comp, ← Spec.map_comp]
    exact congrArg (fun q => iX.hom ≫ Spec.map q) hψR
  have hβ1et : Etale β₁ := by
    haveI : Etale (Spec.map (CommRingCat.ofHom ψ)) :=
      (HasRingHomProperty.Spec_iff (P := @Etale)).mpr hψet
    infer_instance
  have hjunit : ∀ j ∈ J, IsUnit (single (θ' (Finsupp.single j 1)) (1 : k)) := by
    intro j hj
    rw [hθJ ⟨j, hj⟩]
    refine IsUnit.of_mul_eq_one (single (e (0, -ρ (Finsupp.single ⟨j, hj⟩ 1))) 1) ?_
    rw [single_mul_single, mul_one, ← map_add]
    simp only [Prod.mk_add_mk, add_zero, add_neg_cancel, Prod.mk_zero_zero, map_zero]
    rfl
  have hunit : ∀ j ∈ J, IsUnit ((pullback.fst (aMor sB V u)
      (Spec.map (CommRingCat.ofHom (mapDomainRingHom k θ')))).appTop (V.topIso.inv (u j))) :=
    fun j hj => isUnit_fst_appTop sB u θ' _ (pullback.fst _ _) (pullback.snd _ _)
      pullback.condition j (hjunit j hj)
  have hrange := range_subset_V' V u J V' hV' (pullback.fst _ _) hunit
  let l₁ := IsOpenImmersion.lift V'.ι (pullback.fst (aMor sB V u)
    (Spec.map (CommRingCat.ofHom (mapDomainRingHom k θ'))) ≫ V.ι) hrange
  have hl₁ : l₁ ≫ V'.ι = pullback.fst _ _ ≫ V.ι := IsOpenImmersion.lift_fac _ _ hrange
  have hl₁h : l₁ ≫ B.homOfLE hle = pullback.fst _ _ := by
    rw [← cancel_mono V.ι, Category.assoc, Scheme.homOfLE_ι, hl₁]
  have hcomp := homOfLE_comp_aMor sB hle u
  have hcond : l₁ ≫ aMor sB V' u'' = pullback.snd _ _ ≫
      Spec.map (CommRingCat.ofHom (mapDomainRingHom k θ')) := by
    calc l₁ ≫ aMor sB V' u'' = l₁ ≫ B.homOfLE hle ≫ aMor sB V u := by rw [hcomp]
      _ = pullback.fst _ _ ≫ aMor sB V u := by rw [← Category.assoc, hl₁h]
      _ = _ := pullback.condition
  let lam := pullback.lift l₁ (pullback.snd (aMor sB V u)
    (Spec.map (CommRingCat.ofHom (mapDomainRingHom k θ')))) hcond
  have hmucond : (pullback.fst (aMor sB V' u'') (Spec.map (CommRingCat.ofHom
      (mapDomainRingHom k θ'))) ≫ B.homOfLE hle) ≫ aMor sB V u = pullback.snd _ _ ≫
      Spec.map (CommRingCat.ofHom (mapDomainRingHom k θ')) := by
    rw [Category.assoc, hcomp]; exact pullback.condition
  let mu := pullback.lift (pullback.fst (aMor sB V' u'') (Spec.map (CommRingCat.ofHom
      (mapDomainRingHom k θ'))) ≫ B.homOfLE hle) (pullback.snd _ _) hmucond
  have hlm : lam ≫ mu = 𝟙 _ := by
    refine pullback.hom_ext ?_ ?_
    · simp only [mu, lam, Category.assoc, pullback.lift_fst, Category.id_comp]
      rw [← Category.assoc, pullback.lift_fst, hl₁h]
    · simp [mu, lam]
  have hml : mu ≫ lam = 𝟙 _ := by
    refine pullback.hom_ext ?_ ?_
    · simp only [mu, lam, Category.assoc, pullback.lift_fst, Category.id_comp]
      rw [← cancel_mono V'.ι, Category.assoc, hl₁, ← Category.assoc, pullback.lift_fst,
        Category.assoc, Scheme.homOfLE_ι]
    · simp [mu, lam]
  haveI : IsIso lam := ⟨⟨mu, hlm, hml⟩⟩
  refine ⟨lam ≫ β₁, ?_, ?_, ?_⟩
  · have : Etale lam := inferInstance
    infer_instance
  · calc (lam ≫ β₁) ≫ pullback.fst _ _ ≫ V'.ι
        = lam ≫ (β₁ ≫ pullback.fst _ _) ≫ V'.ι := by simp only [Category.assoc]
      _ = (lam ≫ pullback.fst _ _) ≫ V'.ι := by rw [hβ1fst, Category.assoc]
      _ = pullback.fst _ _ ≫ V.ι := by rw [pullback.lift_fst, hl₁]
  · calc (lam ≫ β₁) ≫ pullback.snd _ _
        = lam ≫ β₁ ≫ pullback.snd _ _ := by simp only [Category.assoc]
      _ = (lam ≫ pullback.snd _ _) ≫ Spec.map (CommRingCat.ofHom
            (mapDomainRingHom k (e.toAddMonoidHom.comp (AddMonoidHom.inl P₀ T₀)))) := by
          rw [hβ1snd, Category.assoc]
      _ = _ := by rw [pullback.lift_snd]

end Geometry

end DropUnitsRootChart

open DropUnitsRootChart in
/-- **Extracting roots of the unit base coordinates.** Let `V` be an affine open of a `k`-scheme
`B` with functions `u_1, …, u_r`, `J` a set of indices, `I` its complement and
`V' = V ⊓ ⨅_{j ∈ J} D(u_j)`. Let `θ : ℕ^r → P` be injective on group completions, let `N` be
invertible in `k`, and let `P' = P + (1/N)Θ_J` inside
`P^gp ⊗ ℚ`. If a submonoid `P°` contains the `θ(e_i)`, `i ∈ I`, and `(p, t) ↦ p + t` is a
bijection `P° × (1/N)Θ_J → P'`, then there is an étale morphism
`β : V ×_{𝔸^r} Spec k[P'] × 𝔸^m ⟶ V' ×_{𝔸^I} Spec k[P°] × 𝔸^m` (formed with `u`, `θ`,
respectively `u_I`, `θ° = θ|_{ℕ^I}`) compatible with the projections to `V`, with
`β^* χ^q = χ^q` for `q ∈ P°` and `β^* z_l = z_l`. -/
@[mmp "lem_tzn1_qt_drop_units_root_chart"]
public theorem exists_etale_pullback_addSubmonoid_sup_of_bijOn {k : Type u} [Field k]
    {B : Scheme.{u}} (sB : B ⟶ Spec (.of k)) {V : B.Opens} (hVaff : IsAffineOpen V) {r : ℕ}
    (u : Fin r → Γ(B, V)) (J : Set (ULift.{u} (Fin r)))
    {P : Type u} [AddCommMonoid P] (θ : (ULift.{u} (Fin r) →₀ ℕ) →+ P)
    (hθ : Function.Injective
      (Algebra.GrothendieckAddGroup.lift ((Algebra.GrothendieckAddGroup.of (M := P)).comp θ)))
    {N : ℕ} (hN : (N : k) ≠ 0)
    (Po : AddSubmonoid (ℚ ⊗[ℤ] Algebra.GrothendieckAddGroup P))
    (hPo : ∀ i ∉ J, 1 ⊗ₜ[ℤ] Algebra.GrothendieckAddGroup.of (θ (Finsupp.single i 1)) ∈ Po)
    (m : ℕ) :
    -- the map `P → P^gp ⊗ ℚ`
    let ι : P →+ ℚ ⊗[ℤ] Algebra.GrothendieckAddGroup P :=
      (TensorProduct.mk ℤ ℚ (Algebra.GrothendieckAddGroup P) 1).toAddMonoidHom.comp
        Algebra.GrothendieckAddGroup.of
    -- `Θ_J = θᵍᵖ(ℤ^J)` and `(1/N)Θ_J = {t | N • t ∈ Θ_J}`
    let ΘJ : AddSubgroup (ℚ ⊗[ℤ] Algebra.GrothendieckAddGroup P) :=
      AddSubgroup.closure (Set.range fun j : J ↦ ι (θ (Finsupp.single j.1 1)))
    let T : AddSubgroup (ℚ ⊗[ℤ] Algebra.GrothendieckAddGroup P) :=
      ΘJ.comap (nsmulAddMonoidHom N)
    -- `P' = P + (1/N)Θ_J`
    let P' : AddSubmonoid (ℚ ⊗[ℤ] Algebra.GrothendieckAddGroup P) :=
      AddMonoidHom.mrange ι ⊔ T.toAddSubmonoid
    -- `(p, t) ↦ p + t` is a bijection `P° × (1/N)Θ_J → P'`
    Set.BijOn (fun x : (ℚ ⊗[ℤ] Algebra.GrothendieckAddGroup P) ×
        (ℚ ⊗[ℤ] Algebra.GrothendieckAddGroup P) ↦ x.1 + x.2)
      ((Po : Set (ℚ ⊗[ℤ] Algebra.GrothendieckAddGroup P)) ×ˢ
        (T : Set (ℚ ⊗[ℤ] Algebra.GrothendieckAddGroup P)))
      (P' : Set (ℚ ⊗[ℤ] Algebra.GrothendieckAddGroup P)) →
    -- the morphism `u : V ⟶ 𝔸^r`
    let a : V.toScheme ⟶ Spec (.of (AddMonoidAlgebra k (ULift.{u} (Fin r) →₀ ℕ))) :=
      V.toScheme.toSpecΓ ≫ Spec.map (CommRingCat.ofHom
        (MvPolynomial.eval₂Hom ((Scheme.ΓSpecIso (.of k)).inv ≫ (V.ι ≫ sB).appTop).hom
          fun i : ULift.{u} (Fin r) ↦ V.topIso.inv (u i.down)) :
          CommRingCat.of (AddMonoidAlgebra k (ULift.{u} (Fin r) →₀ ℕ)) ⟶ Γ(V.toScheme, ⊤))
    -- the morphism `Spec k[P'] ⟶ 𝔸^r` induced by `θ`
    let c : Spec (.of (AddMonoidAlgebra k P')) ⟶
        Spec (.of (AddMonoidAlgebra k (ULift.{u} (Fin r) →₀ ℕ))) :=
      Spec.map (CommRingCat.ofHom (AddMonoidAlgebra.mapDomainRingHom k
        ((AddSubmonoid.inclusion (le_sup_left : AddMonoidHom.mrange ι ≤ P')).comp
          (ι.mrangeRestrict.comp θ))))
    -- the open `V' = V ∖ ⋃_{j ∈ J} V(u_j)`
    let V' : B.Opens := V ⊓ ⨅ (j : ULift.{u} (Fin r)) (_ : j ∈ J), B.basicOpen (u j.down)
    -- the morphism `u_I : V' ⟶ 𝔸^I`
    let a' : V'.toScheme ⟶ Spec (.of (AddMonoidAlgebra k ({i : ULift.{u} (Fin r) // i ∉ J} →₀ ℕ))) :=
      V'.toScheme.toSpecΓ ≫ Spec.map (CommRingCat.ofHom
        (MvPolynomial.eval₂Hom ((Scheme.ΓSpecIso (.of k)).inv ≫ (V'.ι ≫ sB).appTop).hom
          fun i : {i : ULift.{u} (Fin r) // i ∉ J} ↦ V'.topIso.inv
            (B.presheaf.map (homOfLE (inf_le_left : V' ≤ V)).op (u i.1.down))) :
          CommRingCat.of (AddMonoidAlgebra k ({i : ULift.{u} (Fin r) // i ∉ J} →₀ ℕ)) ⟶
            Γ(V'.toScheme, ⊤))
    -- the restriction `θ° : ℕ^I → P°` of `θ`
    let θo : ({i : ULift.{u} (Fin r) // i ∉ J} →₀ ℕ) →+ Po :=
      Finsupp.liftAddHom fun i ↦ multiplesHom Po ⟨_, hPo i.1 i.2⟩
    -- the morphism `Spec k[P°] ⟶ 𝔸^I` induced by `θ°`
    let c' : Spec (.of (AddMonoidAlgebra k Po)) ⟶
        Spec (.of (AddMonoidAlgebra k ({i : ULift.{u} (Fin r) // i ∉ J} →₀ ℕ))) :=
      Spec.map (CommRingCat.ofHom (AddMonoidAlgebra.mapDomainRingHom k θo))
    ∃ β : 𝔸(ULift.{u} (Fin m); pullback a c) ⟶ 𝔸(ULift.{u} (Fin m); pullback a' c'),
      Etale β ∧
      -- `pr_{V'} ∘ β = pr_V`
      β ≫ (𝔸(ULift.{u} (Fin m); pullback a' c') ↘ pullback a' c') ≫ pullback.fst a' c' ≫ V'.ι =
        (𝔸(ULift.{u} (Fin m); pullback a c) ↘ pullback a c) ≫ pullback.fst a c ≫ V.ι ∧
      -- `β^* χ^q = χ^q` for `q ∈ P°`
      (∀ hle : Po ≤ P',
        β ≫ (𝔸(ULift.{u} (Fin m); pullback a' c') ↘ pullback a' c') ≫ pullback.snd a' c' =
          (𝔸(ULift.{u} (Fin m); pullback a c) ↘ pullback a c) ≫ pullback.snd a c ≫
            Spec.map (CommRingCat.ofHom
              (AddMonoidAlgebra.mapDomainRingHom k (AddSubmonoid.inclusion hle)))) ∧
      -- `β^* z_l = z_l`
      ∀ l : ULift.{u} (Fin m),
        β.appTop (AffineSpace.coord (pullback a' c') l) = AffineSpace.coord (pullback a c) l := by
  intro ι ΘJ T P' hbij a c V' a' θo c'
  classical
  have hN0 : N ≠ 0 := fun h => hN (by simp [h])
  have hNu : IsUnit (N : k) := hN.isUnit
  have hΦ := injective_liftAddHom_tmul θ hθ J
  obtain ⟨ρ, hρg, hρet⟩ := exists_etale_torus (k := k) hN0 hNu
    (fun j : J => ι (θ (Finsupp.single j.1 1))) hΦ T (fun t => Iff.rfl)
  have hmaps : ∀ (p : Po) (t : T), (p : ℚ ⊗[ℤ] Algebra.GrothendieckAddGroup P) + t ∈ P' :=
    fun p t => hbij.mapsTo (show ((p : ℚ ⊗[ℤ] Algebra.GrothendieckAddGroup P),
      (t : ℚ ⊗[ℤ] Algebra.GrothendieckAddGroup P)) ∈ _ from ⟨p.2, t.2⟩)
  let f : (Po × T) →+ P' :=
    { toFun := fun x => ⟨x.1.1 + x.2.1, hmaps x.1 x.2⟩
      map_zero' := by ext; simp
      map_add' := fun x y => by ext; simp [add_add_add_comm] }
  have hfbij : Function.Bijective f := by
    refine ⟨fun x y hxy => ?_, fun m => ?_⟩
    · have h := hbij.injOn (show (x.1.1, x.2.1) ∈ _ from ⟨x.1.2, x.2.2⟩)
        (show (y.1.1, y.2.1) ∈ _ from ⟨y.1.2, y.2.2⟩) (congrArg Subtype.val hxy)
      have h1 : x.1.1 = y.1.1 := congrArg Prod.fst h
      have h2 : x.2.1 = y.2.1 := congrArg Prod.snd h
      exact Prod.ext (Subtype.ext h1) (Subtype.ext h2)
    · obtain ⟨z, hz, hzm⟩ := hbij.surjOn m.2
      exact ⟨(⟨z.1, hz.1⟩, ⟨z.2, hz.2⟩), Subtype.ext hzm⟩
  let e : Po × T ≃+ P' := AddEquiv.ofBijective f hfbij
  have he : ∀ (p : Po) (t : T), ((e (p, t) : P') : ℚ ⊗[ℤ] Algebra.GrothendieckAddGroup P) =
      p + t := fun p t => rfl
  let θ' : (ULift.{u} (Fin r) →₀ ℕ) →+ P' :=
    (AddSubmonoid.inclusion (le_sup_left : AddMonoidHom.mrange ι ≤ P')).comp
      (ι.mrangeRestrict.comp θ)
  have hθo : ∀ i : {i : ULift.{u} (Fin r) // i ∉ J},
      ((θo (Finsupp.single i 1) : Po) : ℚ ⊗[ℤ] Algebra.GrothendieckAddGroup P) =
        ι (θ (Finsupp.single i.1 1)) := by
    intro i
    simp [θo, Finsupp.liftAddHom_apply_single, multiplesHom_apply, ι]
    rfl
  have hθI : ∀ i : {i : ULift.{u} (Fin r) // i ∉ J},
      θ' (Finsupp.single i.1 1) = e (θo (Finsupp.single i 1), 0) := by
    intro i
    apply Subtype.ext
    rw [he, hθo]
    simp [θ']
  have hθJ : ∀ j : J, θ' (Finsupp.single j.1 1) = e (0, ρ (Finsupp.single j 1)) := by
    intro j
    apply Subtype.ext
    rw [he, hρg]
    simp [θ']
  have hcore : ∃ β₀ : pullback a c ⟶ pullback a' c', Etale β₀ ∧
      β₀ ≫ pullback.fst a' c' ≫ V'.ι = pullback.fst a c ≫ V.ι ∧
      β₀ ≫ pullback.snd a' c' = pullback.snd a c ≫ Spec.map (CommRingCat.ofHom
        (AddMonoidAlgebra.mapDomainRingHom k (e.toAddMonoidHom.comp (AddMonoidHom.inl Po T)))) :=
    exists_etale_pullback_comparison sB hVaff (fun i : ULift.{u} (Fin r) => u i.down) J V' rfl
      inf_le_left e θo θ' ρ hθI hθJ hρet
  obtain ⟨β₀, hβet, hβ1, hβ2⟩ := hcore
  have h1 := AffineSpace.map_over (n := ULift.{u} (Fin m)) β₀
  refine ⟨AffineSpace.map (ULift.{u} (Fin m)) β₀, ?_, ?_, ?_, ?_⟩
  · exact MorphismProperty.of_isPullback (AffineSpace.isPullback_map β₀).flip hβet
  · rw [reassoc_of% h1, hβ1]
  · intro hle
    have hinc : e.toAddMonoidHom.comp (AddMonoidHom.inl Po T) = AddSubmonoid.inclusion hle :=
      AddMonoidHom.ext fun p => Subtype.ext (by
        show ((e (p, 0) : P') : ℚ ⊗[ℤ] Algebra.GrothendieckAddGroup P) = p
        rw [he]; simp)
    rw [hinc] at hβ2
    rw [reassoc_of% h1, hβ2]
  · intro l
    exact AffineSpace.map_appTop_coord β₀ l

end MMP
