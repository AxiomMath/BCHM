module
public import MMP.Formalized.lem_tzn1_affine_toric_torus_principal
public import MMP.Formalized.def_tzn1_affine_toric
public import Mathlib.AlgebraicGeometry.AffineSpace
public import Mathlib.Combinatorics.Quiver.ReflQuiver
public import Mathlib.Data.Finsupp.PWO
public import Mathlib.GroupTheory.MonoidLocalization.Finite
public import Mathlib.LinearAlgebra.FreeModule.PID
public import Mathlib.RingTheory.RegularLocalRing.Defs
public import Mathlib.RingTheory.SimpleRing.Principal

/-!
# The model of a toroidal chart is smooth off its boundary

Let `V` be an open subscheme of a `k`-scheme `B` with functions `u_1, …, u_r ∈ 𝒪(V)`, `Q` a toric
monoid with a homomorphism `θ : ℕ^r → Q` whose group completion `θᵍᵖ : ℤ^r → Qᵍᵖ` is injective, and
`m ≥ 0`. Over a field of characteristic zero the projection `pr_V : M → V` of the model
`M = V ×_{𝔸^r} 𝔸_Q × 𝔸^m` is smooth on the complement of the boundary
`∂M = V ×_{𝔸^r} ∂𝔸_Q × 𝔸^m`. Indeed `M ∖ ∂M = V ×_{𝔸^r} T_Q × 𝔸^m`, the map `T_Q → 𝔸^r` lands in
the torus `𝔾_m^r` and is the homomorphism of tori dual to `θᵍᵖ`; by the elementary divisor theorem
it is, in suitable coordinates, `(t_1, …, t_N) ↦ (t_1^{d_1}, …, t_r^{d_r})` with `d_i ≥ 1`, which
is smooth in characteristic zero, and smoothness is stable under base change and products with
`𝔸^m`.

## Main results

* `smooth_toroidalModel_compl_boundary`: the restriction of `pr_V : M → V` to the open subscheme
  `M ∖ ∂M` is smooth.

## Implementation notes

* The model is written exactly as in `ToroidalChartOverBase`: `M` is the relative affine space
  `𝔸(ULift (Fin m); V ×_{𝔸^r} 𝔸_Q)`, `pr_V` is its structure morphism followed by the first
  projection of the fibre product, and `∂M` is the scheme-theoretic preimage of `∂𝔸_Q`
  (`monoidToricBoundary`) under the projection `M → 𝔸_Q`. The open subscheme `M ∖ ∂M` is the
  complement of the support of this ideal sheaf.
* Abramovich and Karu state smoothness of `M ∖ ∂M → V ∖ D_B`, where `D_B` is the boundary
  divisor of `B`. For a base chart `(V, u)` the projection maps `M ∖ ∂M` into the open subscheme
  `V ∖ D_B`, and a morphism into an open subscheme is smooth if and only if its composite with the
  inclusion is; so the statement is given for the morphism `M ∖ ∂M → V`. In this form neither the
  base chart conditions on `(V, u)` (`IsBaseChart`, `IsSNCBase`) nor the condition that no
  `θ(e_i)` is a unit is used, and they are omitted.
* Abramovich and Karu work over `ℂ`. Characteristic zero is needed: over a field of characteristic
  `p > 0` the chart with `r = 1`, `Q = ℕ`, `θ = p • id`, `V = 𝔸^1`, `u = x` and `m = 0` gives the
  Frobenius-type map `𝔾_m → 𝔾_m`, `t ↦ t^p`, which is not smooth.

## References

* [D. Abramovich, K. Karu, *Weak semistable reduction in characteristic 0*]
-/

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry

universe u

namespace MMP

section SmoothMonoidAlgebra

open AddMonoidAlgebra

private lemma mul_eq_zero_of_sq_eq_bot {C : Type*} [CommRing C] {I : Ideal C} (hI : I ^ 2 = ⊥)
    {x y : C} (hx : x ∈ I) (hy : y ∈ I) : x * y = 0 := by
  have : x * y ∈ I ^ 2 := by rw [pow_two]; exact Ideal.mul_mem_mul hx hy
  rw [hI] at this; simpa using this

private lemma isUnit_of_isUnit_mk {C : Type*} [CommRing C] {I : Ideal C} (hI : I ^ 2 = ⊥) {c : C}
    (h : IsUnit (Ideal.Quotient.mk I c)) : IsUnit c := by
  obtain ⟨u, hu⟩ := h
  obtain ⟨d, hd⟩ := Ideal.Quotient.mk_surjective (↑u⁻¹ : C ⧸ I)
  have h1 : c * d - 1 ∈ I := by
    rw [← Ideal.Quotient.eq_zero_iff_mem, map_sub, map_mul, map_one, hd, ← hu]
    simp
  have := mul_eq_zero_of_sq_eq_bot hI h1 h1
  exact IsUnit.of_mul_eq_one (d * (2 - c * d)) (by linear_combination (-1 : C) * this)

/-- Units lift along a square-zero quotient. -/
private lemma units_map_mk_surjective {C : Type*} [CommRing C] {I : Ideal C} (hI : I ^ 2 = ⊥) :
    Function.Surjective (Units.map (Ideal.Quotient.mk I : C →* C ⧸ I)) := by
  intro u
  obtain ⟨c, hc⟩ := Ideal.Quotient.mk_surjective (u : C ⧸ I)
  have : IsUnit c := isUnit_of_isUnit_mk hI (by rw [hc]; exact u.isUnit)
  refine ⟨this.unit, Units.ext ?_⟩
  simpa using hc

private lemma lift_of' {P G : Type*} [AddCommMonoid P] [AddCommGroup G] (ψ : P →+ G) (p : P) :
    Algebra.GrothendieckAddGroup.lift ψ (Algebra.GrothendieckAddGroup.of p) = ψ p := by
  have h := Algebra.GrothendieckAddGroup.lift.symm_apply_apply ψ
  rw [Algebra.GrothendieckAddGroup.lift_symm_apply] at h
  exact DFunLike.congr_fun h p

private lemma baer_ideal {k C : Type*} [Field k] [CharZero k] [CommRing C]
    [Algebra k C] (I : Ideal C) : Module.Baer ℤ I :=
  letI : DivisibleBy I ℤ :=
    { div := fun x n => ⟨algebraMap k C ((n : k)⁻¹) * x.1, I.mul_mem_left _ x.2⟩
      div_zero := fun x => by ext; simp
      div_cancel := fun {n} x hn => by
        ext
        have hn' : (n : k) ≠ 0 := by exact_mod_cast hn
        have : (n : C) = algebraMap k C n := by simp
        simp only [Submodule.coe_smul_of_tower]
        rw [zsmul_eq_mul, this, ← mul_assoc, ← map_mul, mul_inv_cancel₀ hn', map_one, one_mul] }
  Module.Baer.of_divisible I

/-- The unit `1 + x` for `x` in a square-zero ideal. -/
private def oneAddUnit {C : Type*} [CommRing C] {I : Ideal C} (hI : I ^ 2 = ⊥) (x : I) : Cˣ where
  val := 1 + x.1
  inv := 1 - x.1
  val_inv := by
    have := mul_eq_zero_of_sq_eq_bot hI x.2 x.2
    linear_combination (-1 : C) * this
  inv_val := by
    have := mul_eq_zero_of_sq_eq_bot hI x.2 x.2
    linear_combination (-1 : C) * this

private lemma val_oneAddUnit {C : Type*} [CommRing C] {I : Ideal C} (hI : I ^ 2 = ⊥) (x : I) :
    (oneAddUnit hI x : C) = 1 + x.1 := rfl

private lemma oneAddUnit_add {C : Type*} [CommRing C] {I : Ideal C} (hI : I ^ 2 = ⊥) (x y : I) :
    oneAddUnit hI (x + y) = oneAddUnit hI x * oneAddUnit hI y := by
  apply Units.ext
  have := mul_eq_zero_of_sq_eq_bot hI x.2 y.2
  rw [Units.val_mul, val_oneAddUnit, val_oneAddUnit, val_oneAddUnit]
  have e : ((x + y : I) : C) = x.1 + y.1 := rfl
  rw [e]
  linear_combination (-1 : C) * this

private lemma oneAddUnit_zero {C : Type*} [CommRing C] {I : Ideal C} (hI : I ^ 2 = ⊥) :
    oneAddUnit hI 0 = 1 := by
  apply Units.ext
  simp [val_oneAddUnit]

/-- `x ↦ 1 + x` as a homomorphism from a square-zero ideal to the units. -/
private def oneAddHom {C : Type*} [CommRing C] {I : Ideal C} (hI : I ^ 2 = ⊥) :
    I →+ Additive Cˣ where
  toFun x := Additive.ofMul (oneAddUnit hI x)
  map_zero' := by
    apply Additive.toMul.injective
    apply Units.ext
    simp [val_oneAddUnit]
  map_add' x y := congrArg Additive.ofMul (oneAddUnit_add hI x y)

private lemma mapDomainRingHom_single {k P G : Type*} [Semiring k] [AddMonoid P] [AddMonoid G]
    (ψ : P →+ G) (p : P) (r : k) :
    mapDomainRingHom k ψ (single p r) = single (ψ p) r := by
  rw [mapDomainRingHom_apply, mapDomain_single]

/-- A homomorphism onto `B` lifts any homomorphism from a free abelian group to `B`. -/
public lemma exists_addMonoidHom_lift_of_surjective {G A B : Type*} [AddCommGroup G]
    [Module.Free ℤ G] [AddCommGroup A] [AddCommGroup B] (q : A →+ B)
    (hq : Function.Surjective q) (χ : G →+ B) : ∃ l : G →+ A, ∀ g, q (l g) = χ g := by
  let b := Module.Free.chooseBasis ℤ G
  choose u hu using fun j => hq (χ (b j))
  let l : G →ₗ[ℤ] A := b.constr ℤ u
  have : q.toIntLinearMap.comp l = χ.toIntLinearMap := b.ext fun j => by simpa [l] using hu j
  exact ⟨l.toAddMonoidHom, fun g => DFunLike.congr_fun this g⟩

/-- Two additive maps `P → Cˣ` that agree modulo a square-zero ideal `I` differ, along a map
`ψ : P → G` with injective group completion, by `x ↦ 1 + δ x` for a homomorphism
`δ : G → I`. -/
private lemma exists_addMonoidHom_oneAdd {k : Type*} [Field k] [CharZero k]
    {P G : Type*} [AddCommMonoid P] [AddCommGroup G]
    {C : Type*} [CommRing C] [Algebra k C] {I : Ideal C} (hI : I ^ 2 = ⊥)
    (ψ : P →+ G) (hψ : Function.Injective (Algebra.GrothendieckAddGroup.lift ψ))
    (A : P → Cˣ) (hAadd : ∀ p q, A (p + q) = A p * A q) (hA0 : A 0 = 1)
    (v : P → Cˣ) (hvadd : ∀ p q, v (p + q) = v p * v q) (hv0 : v 0 = 1)
    (hAv : ∀ p, Units.map (Ideal.Quotient.mk I : C →* C ⧸ I) (A p) =
      Units.map (Ideal.Quotient.mk I : C →* C ⧸ I) (v p)) :
    ∃ Δ : G →+ I, ∀ p, oneAddUnit hI (Δ (ψ p)) = A p * (v p)⁻¹ := by
  have hmem : ∀ p, ((A p * (v p)⁻¹ : Cˣ) : C) - 1 ∈ I := by
    intro p
    rw [← Ideal.Quotient.eq_zero_iff_mem, map_sub, map_one, sub_eq_zero]
    have : Units.map (Ideal.Quotient.mk I : C →* C ⧸ I) (A p * (v p)⁻¹) = 1 := by
      rw [map_mul, map_inv, hAv, mul_inv_cancel]
    exact congrArg Units.val this
  let η0 : P → I := fun p => ⟨((A p * (v p)⁻¹ : Cˣ) : C) - 1, hmem p⟩
  have hη0 : ∀ p, oneAddUnit hI (η0 p) = A p * (v p)⁻¹ := by
    intro p
    apply Units.ext
    rw [val_oneAddUnit]
    show 1 + (((A p * (v p)⁻¹ : Cˣ) : C) - 1) = _
    ring
  have hinj : ∀ x y : I, oneAddUnit hI x = oneAddUnit hI y → x = y := by
    intro x y h
    have := congrArg Units.val h
    rw [val_oneAddUnit, val_oneAddUnit] at this
    exact Subtype.ext (add_left_cancel this)
  let η : P →+ I :=
    { toFun := η0
      map_zero' := by
        apply hinj
        rw [hη0, hA0, hv0, oneAddUnit_zero]; simp
      map_add' := by
        intro p q
        apply hinj
        rw [oneAddUnit_add, hη0, hη0, hη0, hAadd, hvadd]
        simp only [mul_inv_rev]
        ac_rfl }
  obtain ⟨Δ, hΔ⟩ := (baer_ideal (k := k) I).extension_property_addMonoidHom
    (Algebra.GrothendieckAddGroup.lift ψ) hψ (Algebra.GrothendieckAddGroup.lift η)
  have hΔp : ∀ p, Δ (ψ p) = η0 p := by
    intro p
    have := DFunLike.congr_fun hΔ (Algebra.GrothendieckAddGroup.of p)
    rw [AddMonoidHom.comp_apply, lift_of', lift_of'] at this
    exact this
  exact ⟨Δ, fun p => by rw [hΔp, hη0]⟩

/-- A character of a free abelian group `G` modulo a square-zero ideal `I`, which lifts along
`ψ : P → G` (with injective group completion) to units of `C`, lifts to a character of `G`
with values in the units of `C`. -/
public lemma exists_addMonoidHom_lift_units {k : Type*} [Field k] [CharZero k]
    {P G : Type*} [AddCommMonoid P] [AddCommGroup G] [Module.Free ℤ G]
    {C : Type*} [CommRing C] [Algebra k C] {I : Ideal C} (hI : I ^ 2 = ⊥)
    (ψ : P →+ G) (hψ : Function.Injective (Algebra.GrothendieckAddGroup.lift ψ))
    (A : P → Cˣ) (hAadd : ∀ p q, A (p + q) = A p * A q) (hA0 : A 0 = 1)
    (χa : G →+ Additive (C ⧸ I)ˣ)
    (hAq : ∀ p, Units.map (Ideal.Quotient.mk I : C →* C ⧸ I) (A p) =
      Additive.toMul (χa (ψ p))) :
    ∃ ũ : G →+ Additive Cˣ,
      (∀ g, MonoidHom.toAdditive (Units.map (Ideal.Quotient.mk I : C →* C ⧸ I)) (ũ g) =
        χa g) ∧
      ∀ p, ũ (ψ p) = Additive.ofMul (A p) := by
  have hsurj : Function.Surjective
      (MonoidHom.toAdditive (Units.map (Ideal.Quotient.mk I : C →* C ⧸ I))) := fun y => by
    obtain ⟨x, hx⟩ := units_map_mk_surjective hI (Additive.toMul y)
    exact ⟨Additive.ofMul x, congrArg Additive.ofMul hx⟩
  obtain ⟨l, hl⟩ := exists_addMonoidHom_lift_of_surjective _ hsurj χa
  obtain ⟨Δ, hΔ⟩ := exists_addMonoidHom_oneAdd (k := k) hI ψ hψ A hAadd hA0
    (fun p => Additive.toMul (l (ψ p))) (fun p q => by simp [map_add]) (by simp)
    (fun p => (hAq p).trans (congrArg Additive.toMul (hl (ψ p)).symm))
  refine ⟨l + (oneAddHom hI).comp Δ, fun g => ?_, fun p => ?_⟩
  · rw [AddMonoidHom.add_apply, AddMonoidHom.comp_apply, map_add, hl]
    have : MonoidHom.toAdditive (Units.map (Ideal.Quotient.mk I : C →* C ⧸ I))
        (oneAddHom hI (Δ g)) = 0 := by
      apply Additive.toMul.injective
      apply Units.ext
      show Ideal.Quotient.mk I (1 + (Δ g).1) = 1
      rw [map_add, map_one, Ideal.Quotient.eq_zero_iff_mem.2 (Δ g).2, add_zero]
    rw [this, add_zero]
  · apply Additive.toMul.injective
    show Additive.toMul (l (ψ p)) * oneAddUnit hI (Δ (ψ p)) = A p
    rw [hΔ, mul_left_comm, mul_inv_cancel, mul_one]

/-- Let `a` be a character of `P` and `χ` a character of a free abelian group `G` modulo a
square-zero ideal `I` which agree along `ψ : P → G` (with injective group completion). Then `χ`
lifts to a character of `G` extending `a` along `ψ`. -/
public lemma exists_monoidHom_lift_of_sq_eq_bot {k : Type*} [Field k] [CharZero k]
    {P G : Type*} [AddCommMonoid P] [AddCommGroup G] [Module.Free ℤ G]
    {C : Type*} [CommRing C] [Algebra k C] {I : Ideal C} (hI : I ^ 2 = ⊥)
    (ψ : P →+ G) (hψ : Function.Injective (Algebra.GrothendieckAddGroup.lift ψ))
    (a : Multiplicative P →* C) (χ : Multiplicative G →* C ⧸ I)
    (h : ∀ p, Ideal.Quotient.mk I (a (Multiplicative.ofAdd p)) =
      χ (Multiplicative.ofAdd (ψ p))) :
    ∃ γ : Multiplicative G →* C, (∀ x, Ideal.Quotient.mk I (γ x) = χ x) ∧
      ∀ p, γ (Multiplicative.ofAdd (ψ p)) = a (Multiplicative.ofAdd p) := by
  have hA : ∀ p, IsUnit (a (Multiplicative.ofAdd p)) := fun p =>
    isUnit_of_isUnit_mk hI (by rw [h]; exact (Group.isUnit _).map χ)
  obtain ⟨A, hAval⟩ : ∃ A : P → Cˣ, ∀ p, (A p : C) = a (Multiplicative.ofAdd p) :=
    ⟨fun p => (hA p).unit, fun p => (hA p).unit_spec⟩
  let χa : G →+ Additive (C ⧸ I)ˣ := AddMonoidHom.toMultiplicativeLeft.symm χ.toHomUnits
  obtain ⟨ũ, hũq, hũp⟩ := exists_addMonoidHom_lift_units (k := k) hI ψ hψ A
    (fun p q => Units.ext (by simp [hAval, ofAdd_add])) (Units.ext (by simp [hAval]))
    χa (fun p => Units.ext (by
      show Ideal.Quotient.mk I (A p : C) = χ (Multiplicative.ofAdd (ψ p))
      rw [hAval, h]))
  refine ⟨(Units.coeHom C).comp (AddMonoidHom.toMultiplicativeLeft ũ), fun x => ?_,
    fun p => ?_⟩
  · exact congrArg Units.val (congrArg Additive.toMul (hũq (Multiplicative.toAdd x)))
  · exact (congrArg Units.val (congrArg Additive.toMul (hũp p))).trans (hAval p)

/-- The monoid algebra `k[G]` of a free abelian group is formally smooth over `k[P]` along a
homomorphism `ψ : P → G` whose group completion is injective, in characteristic zero. -/
private theorem formallySmooth_aux {k : Type*} [Field k] [CharZero k]
    {P G : Type*} [AddCommMonoid P] [AddCommGroup G] [Module.Free ℤ G]
    (ψ : P →+ G) (hψ : Function.Injective (Algebra.GrothendieckAddGroup.lift ψ)) :
    letI := (mapDomainRingHom k ψ).toAlgebra
    Algebra.FormallySmooth (AddMonoidAlgebra k P) (AddMonoidAlgebra k G) := by
  letI := (mapDomainRingHom k ψ).toAlgebra
  apply Algebra.FormallySmooth.of_comp_surjective
  intro C _ _ I hI f
  letI : Algebra k C :=
    ((algebraMap (AddMonoidAlgebra k P) C).comp (algebraMap k (AddMonoidAlgebra k P))).toAlgebra
  let χ0 : Multiplicative G →* C ⧸ I := (f.toRingHom : AddMonoidAlgebra k G →* C ⧸ I).comp
    (AddMonoidAlgebra.of k G)
  let a : Multiplicative P →* C :=
    (algebraMap (AddMonoidAlgebra k P) C : AddMonoidAlgebra k P →* C).comp
      (AddMonoidAlgebra.of k P)
  have halg : ∀ p : P, Ideal.Quotient.mk I (a (Multiplicative.ofAdd p)) =
      χ0 (Multiplicative.ofAdd (ψ p)) := fun p => by
    have h1 := f.commutes (single p 1)
    rw [show algebraMap (AddMonoidAlgebra k P) (AddMonoidAlgebra k G) (single p 1) =
      single (ψ p) 1 from mapDomainRingHom_single ψ p 1] at h1
    exact h1.symm
  obtain ⟨γ, hγq, hγψ⟩ := exists_monoidHom_lift_of_sq_eq_bot (k := k) hI ψ hψ a χ0 halg
  let g : AddMonoidAlgebra k G →ₐ[k] C := AddMonoidAlgebra.lift k C G γ
  have hg : ∀ x : G, g (single x 1) = γ (Multiplicative.ofAdd x) := fun x => by
    simp [g, AddMonoidAlgebra.lift_single]
  have e1 : ∀ r : k, g (single 0 r) = algebraMap (AddMonoidAlgebra k P) C (single 0 r) :=
    g.commutes
  have e3 : ∀ r : k, algebraMap (AddMonoidAlgebra k P) (AddMonoidAlgebra k G) (single (0:P) r) =
      single 0 r := fun r => (mapDomainRingHom_single ψ 0 r).trans (by rw [map_zero])
  have hgf : (Ideal.Quotient.mk I).comp (g : AddMonoidAlgebra k G →+* C) =
      (f : AddMonoidAlgebra k G →+* C ⧸ I) := by
    refine AddMonoidAlgebra.ringHom_ext (fun r => ?_) (fun x => ?_)
    · have e2 := f.commutes (single (0:P) r)
      rw [e3] at e2
      show Ideal.Quotient.mk I (g (single 0 r)) = f (single 0 r)
      rw [e1, e2]; rfl
    · show Ideal.Quotient.mk I (g (single x 1)) = f (single x 1)
      rw [hg]
      exact hγq (Multiplicative.ofAdd x)
  have hga : (g : AddMonoidAlgebra k G →+* C).comp (mapDomainRingHom k ψ) =
      algebraMap (AddMonoidAlgebra k P) C := by
    refine AddMonoidAlgebra.ringHom_ext (fun r => ?_) (fun x => ?_)
    · show g (mapDomainRingHom k ψ (single 0 r)) = _
      rw [mapDomainRingHom_single, map_zero, e1]
    · show g (mapDomainRingHom k ψ (single x 1)) = _
      rw [mapDomainRingHom_single, hg]
      exact hγψ x
  let g' : AddMonoidAlgebra k G →ₐ[AddMonoidAlgebra k P] C :=
    { (g : AddMonoidAlgebra k G →+* C) with
      commutes' := fun x => DFunLike.congr_fun hga x }
  exact ⟨g', AlgHom.ext fun x => DFunLike.congr_fun hgf x⟩

/-- In characteristic zero, the homomorphism `k[P] → k[G]` induced by `ψ : P → G` is smooth when
`P` is finitely generated, `G` is finitely generated free abelian and `ψᵍᵖ` is injective. -/
private theorem smooth_mapDomainRingHom {k : Type*} [Field k] [CharZero k]
    {P G : Type*} [AddCommMonoid P] [AddMonoid.FG P] [AddCommGroup G] [Module.Free ℤ G]
    [Module.Finite ℤ G]
    (ψ : P →+ G) (hψ : Function.Injective (Algebra.GrothendieckAddGroup.lift ψ)) :
    (mapDomainRingHom k ψ).Smooth := by
  letI := (mapDomainRingHom k ψ).toAlgebra
  haveI := formallySmooth_aux (k := k) ψ hψ
  haveI : IsScalarTower k (AddMonoidAlgebra k P) (AddMonoidAlgebra k G) :=
    IsScalarTower.of_algebraMap_eq (fun r => by
      show single 0 r = mapDomainRingHom k ψ (single 0 r)
      rw [mapDomainRingHom_single, map_zero])
  haveI : AddMonoid.FG G :=
    AddGroup.fg_iff_addMonoid_fg.1 (Module.Finite.iff_addGroup_fg.1 inferInstance)
  haveI : Algebra.FiniteType k (AddMonoidAlgebra k P) := AddMonoidAlgebra.finiteType_of_fg k P
  haveI : Algebra.FiniteType k (AddMonoidAlgebra k G) := AddMonoidAlgebra.finiteType_of_fg k G
  haveI : Algebra.FinitePresentation k (AddMonoidAlgebra k G) :=
    Algebra.FinitePresentation.of_finiteType.1 inferInstance
  haveI : Algebra.FinitePresentation (AddMonoidAlgebra k P) (AddMonoidAlgebra k G) :=
    Algebra.FinitePresentation.of_restrict_scalars_finitePresentation k _ _
  exact ⟨inferInstance, inferInstance⟩

/-- The group completion of a toric monoid is a free abelian group of finite rank. -/
private lemma free_finite_groupCompletion (Q : Type*) [AddCommMonoid Q] [IsToricAddMonoid Q] :
    Module.Free ℤ (Algebra.GrothendieckAddGroup Q) ∧
      Module.Finite ℤ (Algebra.GrothendieckAddGroup Q) := by
  haveI : Module.Finite ℤ (Algebra.GrothendieckAddGroup Q) :=
    Module.Finite.iff_addGroup_fg.2 (AddGroup.fg_iff_addMonoid_fg.2 inferInstance)
  have htf : ∀ (n : ℕ) (x : Algebra.GrothendieckAddGroup Q), n ≠ 0 → n • x = 0 → x = 0 := by
    intro n x hn hx
    have hx' : x ∈ Set.range (Algebra.GrothendieckAddGroup.of (M := Q)) := by
      refine IsToricAddMonoid.mem_range_of_nsmul_mem_range x hn ?_
      rw [hx]; exact ⟨0, map_zero _⟩
    obtain ⟨q, rfl⟩ := hx'
    have h1 : Algebra.GrothendieckAddGroup.of (n • q) =
        Algebra.GrothendieckAddGroup.of (n • (0 : Q)) := by
      rw [map_nsmul, map_nsmul, map_zero, hx, smul_zero]
    have h2 : n • q = n • (0 : Q) := Algebra.GrothendieckAddGroup.of_injective h1
    have h3 : q = 0 := HasUniqueDiv.nsmul_right_injective hn (by simpa using h2)
    rw [h3, map_zero]
  haveI : Module.IsTorsionFree ℤ (Algebra.GrothendieckAddGroup Q) := by
    refine ⟨fun r hr x y hxy => ?_⟩
    have hr0 : r ≠ 0 := hr.ne_zero
    have h : r • (x - y) = 0 := by
      rw [smul_sub]; exact sub_eq_zero.2 hxy
    refine sub_eq_zero.1 (htf r.natAbs _ (Int.natAbs_ne_zero.2 hr0) ?_)
    rcases Int.natAbs_eq r with h' | h'
    · rw [← natCast_zsmul, ← h']; exact h
    · rw [← natCast_zsmul, show ((r.natAbs : ℕ) : ℤ) = -r by omega, neg_smul, h, neg_zero]
  exact ⟨Module.free_of_finite_type_torsion_free', inferInstance⟩

end SmoothMonoidAlgebra

section Geometry

/-- Let `T → X` be an open immersion such that `T → R` is smooth, and `S = V ×_R X`. If `M → S`
is smooth and `Y → M` is an open immersion whose image in `X` lies in the image of `T`, then
`Y → M → S → V` is smooth. -/
private theorem smooth_comp_of_range {V R X T S M Y : Scheme.{u}} (F : V ⟶ R) (τ : X ⟶ R)
    (j : T ⟶ X) [IsOpenImmersion j] [Smooth (j ≫ τ)] (S₁ : S ⟶ V) (S₂ : S ⟶ X)
    (hS : IsPullback S₁ S₂ F τ) (ρ : M ⟶ S) [Smooth ρ] (e : Y ⟶ M) [IsOpenImmersion e]
    (hrange : Set.range (e ≫ ρ ≫ S₂) ⊆ Set.range j) :
    Smooth (e ≫ ρ ≫ S₁) := by
  have hH1 : IsPullback (pullback.fst S₂ j) (pullback.snd S₂ j) S₂ j :=
    IsPullback.of_hasPullback _ _
  have hpaste : IsPullback (pullback.fst S₂ j ≫ S₁) (pullback.snd S₂ j) F (j ≫ τ) :=
    hH1.paste_horiz hS
  have hZ : Smooth (pullback.fst S₂ j ≫ S₁) :=
    MorphismProperty.of_isPullback (P := @Smooth) hpaste.flip inferInstance
  let lft : pullback (ρ ≫ S₂) j ⟶ pullback S₂ j :=
    pullback.lift (pullback.fst _ _ ≫ ρ) (pullback.snd _ _)
      (by rw [Category.assoc, pullback.condition])
  have houter : IsPullback (lft ≫ pullback.snd S₂ j) (pullback.fst (ρ ≫ S₂) j) j (ρ ≫ S₂) := by
    have : lft ≫ pullback.snd S₂ j = pullback.snd (ρ ≫ S₂) j := pullback.lift_snd _ _ _
    rw [this]
    exact (IsPullback.of_hasPullback _ _).flip
  have hleft : IsPullback lft (pullback.fst (ρ ≫ S₂) j) (pullback.fst S₂ j) ρ :=
    IsPullback.of_right houter (pullback.lift_fst _ _ _) hH1.flip
  have hlft : Smooth lft := MorphismProperty.of_isPullback (P := @Smooth) hleft.flip inferInstance
  let l : Y ⟶ pullback (ρ ≫ S₂) j :=
    pullback.lift e (IsOpenImmersion.lift j (e ≫ ρ ≫ S₂) hrange)
      (by rw [IsOpenImmersion.lift_fac])
  have hl : l ≫ pullback.fst (ρ ≫ S₂) j = e := pullback.lift_fst _ _ _
  haveI : IsOpenImmersion l := by
    haveI : IsOpenImmersion (l ≫ pullback.fst (ρ ≫ S₂) j) := by rw [hl]; infer_instance
    exact IsOpenImmersion.of_comp l (pullback.fst (ρ ≫ S₂) j)
  have : e ≫ ρ ≫ S₁ = l ≫ lft ≫ (pullback.fst S₂ j ≫ S₁) := by
    have hlf : lft ≫ pullback.fst S₂ j = pullback.fst (ρ ≫ S₂) j ≫ ρ := pullback.lift_fst _ _ _
    rw [← Category.assoc lft, hlf, Category.assoc, ← Category.assoc l, hl]
  rw [this]
  infer_instance

end Geometry

private lemma mem_support_comap_iff {M X : Scheme.{u}} (I : X.IdealSheafData) (p : M ⟶ X)
    (x : M) : x ∈ (I.comap p).support ↔ p x ∈ I.support := by
  rw [Scheme.IdealSheafData.support_comap]
  rfl

/-- Over a field of characteristic zero, for an arbitrary morphism `F : V → 𝔸^r`, the projection
to `V` of the model `V ×_{𝔸^r} 𝔸_Q × 𝔸^m` is smooth on the complement of its boundary, provided
`θᵍᵖ` is injective. -/
private theorem smooth_toroidalModel_compl_boundary_aux {k : Type u} [Field k] [CharZero k]
    {V : Scheme.{u}} {r : ℕ}
    (F : V ⟶ Spec (.of (AddMonoidAlgebra k (ULift.{u} (Fin r) →₀ ℕ))))
    (Q : Type u) [AddCommMonoid Q] [IsToricAddMonoid Q] (θ : (ULift.{u} (Fin r) →₀ ℕ) →+ Q)
    (hθ : Function.Injective
      (Algebra.GrothendieckAddGroup.lift ((Algebra.GrothendieckAddGroup.of (M := Q)).comp θ)))
    (m : ℕ) :
    Smooth (Scheme.Opens.ι ((monoidToricBoundary k Q).comap
        ((𝔸(ULift.{u} (Fin m); pullback F
          (Spec.map (CommRingCat.ofHom (AddMonoidAlgebra.mapDomainRingHom k θ)))) ↘ _) ≫
          pullback.snd F
            (Spec.map (CommRingCat.ofHom (AddMonoidAlgebra.mapDomainRingHom k θ))))).support.compl ≫
      (𝔸(ULift.{u} (Fin m); _) ↘ _) ≫
      pullback.fst F (Spec.map (CommRingCat.ofHom (AddMonoidAlgebra.mapDomainRingHom k θ)))) := by
  classical
  obtain ⟨hfree, hfin⟩ := free_finite_groupCompletion Q
  haveI := hfree
  haveI := hfin
  obtain ⟨S, hS⟩ : ∃ S : Finset Q, AddSubmonoid.closure (S : Set Q) = ⊤ :=
    AddSubmonoid.exists_of_isAddFG ⊤
  have hg : AddSubmonoid.closure (Set.range (Subtype.val : {x // x ∈ S} → Q)) = ⊤ := by
    simpa using hS
  haveI hj : IsOpenImmersion (Spec.map (CommRingCat.ofHom (AddMonoidAlgebra.mapDomainRingHom k
      (Algebra.GrothendieckAddGroup.of (M := Q))))) :=
    (isOpenImmersion_and_range_eq_basicOpen_of_closure_range_eq_top k
      (Subtype.val : {x // x ∈ S} → Q) hg).1
  haveI : AddMonoid.FG (ULift.{u} (Fin r) →₀ ℕ) := AddCommMonoid.fg_of_wellQuasiOrderedLE
  haveI hσ : Smooth (Spec.map (CommRingCat.ofHom (AddMonoidAlgebra.mapDomainRingHom k
      (Algebra.GrothendieckAddGroup.of (M := Q)))) ≫
      Spec.map (CommRingCat.ofHom (AddMonoidAlgebra.mapDomainRingHom k θ))) := by
    rw [← Spec.map_comp, ← CommRingCat.ofHom_comp, ← AddMonoidAlgebra.mapDomainRingHom_comp,
      HasRingHomProperty.Spec_iff (P := @Smooth)]
    exact smooth_mapDomainRingHom _ hθ
  refine smooth_comp_of_range F _ (Spec.map (CommRingCat.ofHom
    (AddMonoidAlgebra.mapDomainRingHom k (Algebra.GrothendieckAddGroup.of (M := Q))))) _ _
    (IsPullback.of_hasPullback F _) _ _ ?_
  rintro _ ⟨z, rfl⟩
  by_contra hnot
  refine z.2 ((mem_support_comap_iff _ _ _).2 ?_)
  have h1 : ∀ x, x ∈ (monoidToricBoundary k Q).support ↔ x ∈ closure (Set.range
      (Spec.map (CommRingCat.ofHom (AddMonoidAlgebra.mapDomainRingHom k
        (Algebra.GrothendieckAddGroup.of (M := Q))))).base)ᶜ := by
    intro x
    unfold monoidToricBoundary
    exact Set.ext_iff.1 (Scheme.IdealSheafData.coe_support_vanishingIdeal _) x
  exact (h1 _).2 (subset_closure hnot)

/-- Over a field of characteristic zero, the projection `pr_V : M → V` of the model
`M = V ×_{𝔸^r} 𝔸_Q × 𝔸^m` of a toroidal chart is smooth on the complement of the boundary
`∂M = V ×_{𝔸^r} ∂𝔸_Q × 𝔸^m`, provided `θᵍᵖ` is injective. -/
@[mmp "lem_tzn1_model_smooth_off_boundary"]
public theorem smooth_toroidalModel_compl_boundary {k : Type u} [Field k] [CharZero k]
    {B : Scheme.{u}} (sB : B ⟶ Spec (.of k)) (V : B.Opens) {r : ℕ} (u : Fin r → Γ(B, V))
    (Q : Type u) [AddCommMonoid Q] [IsToricAddMonoid Q] (θ : (ULift.{u} (Fin r) →₀ ℕ) →+ Q)
    (hθ : Function.Injective
      (Algebra.GrothendieckAddGroup.lift ((Algebra.GrothendieckAddGroup.of (M := Q)).comp θ)))
    (m : ℕ) :
    Smooth (Scheme.Opens.ι ((monoidToricBoundary k Q).comap
        ((𝔸(ULift.{u} (Fin m); pullback
          (V.toScheme.toSpecΓ ≫ Spec.map (CommRingCat.ofHom
            (MvPolynomial.eval₂Hom ((Scheme.ΓSpecIso (.of k)).inv ≫ (V.ι ≫ sB).appTop).hom
              fun i : ULift.{u} (Fin r) ↦ V.topIso.inv (u i.down)) :
              CommRingCat.of (AddMonoidAlgebra k (ULift.{u} (Fin r) →₀ ℕ)) ⟶ Γ(V.toScheme, ⊤)))
          (Spec.map (CommRingCat.ofHom (AddMonoidAlgebra.mapDomainRingHom k θ)))) ↘ _) ≫
          pullback.snd
            (V.toScheme.toSpecΓ ≫ Spec.map (CommRingCat.ofHom
              (MvPolynomial.eval₂Hom ((Scheme.ΓSpecIso (.of k)).inv ≫ (V.ι ≫ sB).appTop).hom
                fun i : ULift.{u} (Fin r) ↦ V.topIso.inv (u i.down)) :
                CommRingCat.of (AddMonoidAlgebra k (ULift.{u} (Fin r) →₀ ℕ)) ⟶
                  Γ(V.toScheme, ⊤)))
            (Spec.map (CommRingCat.ofHom (AddMonoidAlgebra.mapDomainRingHom k θ))))).support.compl ≫
      (𝔸(ULift.{u} (Fin m); _) ↘ _) ≫
      pullback.fst
        (V.toScheme.toSpecΓ ≫ Spec.map (CommRingCat.ofHom
          (MvPolynomial.eval₂Hom ((Scheme.ΓSpecIso (.of k)).inv ≫ (V.ι ≫ sB).appTop).hom
            fun i : ULift.{u} (Fin r) ↦ V.topIso.inv (u i.down)) :
            CommRingCat.of (AddMonoidAlgebra k (ULift.{u} (Fin r) →₀ ℕ)) ⟶ Γ(V.toScheme, ⊤)))
        (Spec.map (CommRingCat.ofHom (AddMonoidAlgebra.mapDomainRingHom k θ)))) :=
  smooth_toroidalModel_compl_boundary_aux _ Q θ hθ m

end MMP
