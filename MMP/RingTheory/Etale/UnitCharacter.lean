module
public import MMP.Formalized.lem_tzn1_base_change_chart_roots
public import Mathlib.Algebra.AffineMonoid.Basic
public import Mathlib.Algebra.Order.Star.Basic
public import Mathlib.GroupTheory.MonoidLocalization.Finite
public import Mathlib.RingTheory.RegularLocalRing.Defs

/-!
# A character of a monoid through prescribed units

Let `Q` be a finitely generated commutative monoid, written additively, with group completion
`Qᵍᵖ`, let `e_i` be the standard basis of `ℕ^ι`, and let `θ : ℕ^ι → Q` be a monoid homomorphism
whose induced map `θᵍᵖ : ℤ^ι → Qᵍᵖ` is injective. Let `R` be a `ℚ`-algebra and `ε_i ∈ Rˣ` for
`i ∈ ι`. Then there are a finite, étale, faithfully flat `R`-algebra `R'` and a group
homomorphism `λ : Qᵍᵖ → R'ˣ` with `λ(θ(e_i)) = ε_i` for every `i`.

One may take `R' = R[η_i : i ∈ ι]/(η_i^N - ε_i : i ∈ ι)` for a suitable positive integer `N`:
the saturation `S` of `Γ₀ = θᵍᵖ(ℤ^ι)` in `Qᵍᵖ` is a direct summand, `S / Γ₀` is finite of some
order `N`, and the map `x ↦ (θᵍᵖ)⁻¹(N x)` on `S`, extended by `0` on a complement of `S` and
composed with `ℤ^ι → R'ˣ`, `e_i ↦ η_i`, is a character `λ` with `λ(θ(e_i)) = ε_i`.

## Main results

* `exists_finite_etale_faithfullyFlat_character_eq`: the algebra `R'` and the character `λ`.

## Implementation notes

* `ℕ^ι` is `ι →₀ ℕ` for an arbitrary index type `ι`, and `e_i` is `Finsupp.single i 1`. The
  injectivity of `θᵍᵖ` forces `ι` to be finite, since `Qᵍᵖ` is finitely generated.
* `θᵍᵖ` is `Algebra.GrothendieckAddGroup.lift (Algebra.GrothendieckAddGroup.of.comp θ)`, and a
  group homomorphism `Qᵍᵖ → R'ˣ` is a monoid homomorphism
  `Multiplicative (Algebra.GrothendieckAddGroup Q) →* R'ˣ`.
* In [AK00] `Q` is toric and `R` is a `ℂ`-algebra. Building `R'` and `λ` only uses that `Q` is
  finitely generated (so that `Qᵍᵖ` is finitely generated and `Qᵍᵖ / S` is finitely generated and
  torsion free, hence free) and that `N` is invertible in `R`; so `Q` is only assumed finitely
  generated and `R` a `ℚ`-algebra. A toric monoid (`IsToricAddMonoid`) is finitely generated.
* Instead of splitting off the saturation, the coordinate functions of `ℤ^ι` are extended to
  `ℚ`-valued homomorphisms on `Qᵍᵖ` (as `ℚ` is an injective `ℤ`-module) and denominators are
  cleared with a common integer `N`; this gives homomorphisms `z_i : Qᵍᵖ → ℤ` with
  `z_i(θ(e_j)) = N δ_{ij}`, and `λ(x) = ∏ η_i ^ z_i(x)`.

## References

* [D. Abramovich, K. Karu, *Weak semistable reduction in characteristic 0*][AK00]
-/

universe u v w

namespace MMP

section aux

open Algebra.GrothendieckAddGroup

private theorem lift_of_apply' {M G : Type*} [AddCommMonoid M] [AddCommGroup G] (f : M →+ G)
    (a : M) : lift f (of a) = f a := by
  have h := DFunLike.congr_fun (Equiv.symm_apply_apply (lift (M := M) (G := G)) f) a
  rwa [lift_symm_apply] at h

private theorem exists_int_functionals {G : Type v} [AddCommGroup G] [Module.Finite ℤ G]
    {ι : Type w} [Finite ι] [DecidableEq ι] (ψ : (ι →₀ ℤ) →ₗ[ℤ] G) (hψ : Function.Injective ψ) :
    ∃ (d : ℕ) (z : ι → G →+ ℤ), d ≠ 0 ∧
      ∀ i j, z i (ψ (Finsupp.single j 1)) = if i = j then (d : ℤ) else 0 := by
  haveI : Module.Injective ℤ ℚ := (Module.Baer.of_divisible ℚ).injective
  haveI := Fintype.ofFinite ι
  have hext : ∀ i, ∃ h : G →ₗ[ℤ] ℚ, ∀ f, h (ψ f) = (f i : ℚ) := by
    intro i
    obtain ⟨h, hh⟩ := Module.Injective.extension_property ℤ ℚ (ι →₀ ℤ) G ψ hψ
      ((Algebra.linearMap ℤ ℚ).comp (Finsupp.lapply i))
    refine ⟨h, fun f => ?_⟩
    have := LinearMap.congr_fun hh f
    simpa using this
  choose h hh using hext
  obtain ⟨s, hs⟩ := (Module.finite_def.1 (inferInstance : Module.Finite ℤ G))
  let d : ℕ := ∏ i, ∏ x ∈ s, (h i x).den
  have hd : d ≠ 0 :=
    Finset.prod_ne_zero_iff.2 fun i _ => Finset.prod_ne_zero_iff.2 fun x _ => (h i x).den_nz
  have hint : ∀ i x, ∃ n : ℤ, (n : ℚ) = d * h i x := by
    intro i
    let T : Submodule ℤ G :=
      Submodule.comap ((d : ℤ) • h i) (LinearMap.range (Algebra.linearMap ℤ ℚ))
    have hsT : (s : Set G) ⊆ T := by
      intro x hx
      have h1 : (h i x).den ∣ d :=
        (Finset.dvd_prod_of_mem (fun x => (h i x).den) hx).trans
          (Finset.dvd_prod_of_mem (fun i => ∏ x ∈ s, (h i x).den) (Finset.mem_univ i))
      obtain ⟨c, hc⟩ := h1
      refine ⟨c * (h i x).num, ?_⟩
      have := Rat.mul_den_eq_num (h i x)
      simp only [Algebra.linearMap_apply, LinearMap.smul_apply, zsmul_eq_mul, eq_intCast,
        Int.cast_natCast]
      rw [show (d : ℚ) = (h i x).den * c by exact_mod_cast hc]
      push_cast
      rw [← this]
      ring
    have hle : (⊤ : Submodule ℤ G) ≤ T := hs.ge.trans (Submodule.span_le.2 hsT)
    intro x
    obtain ⟨n, hn⟩ := Submodule.mem_comap.1 (hle (Submodule.mem_top (x := x)))
    refine ⟨n, ?_⟩
    simpa using hn
  choose zf hz using hint
  let z : ι → G →+ ℤ := fun i => AddMonoidHom.mk' (zf i) (fun a b => by
    apply Int.cast_injective (α := ℚ)
    rw [Int.cast_add, hz, hz, hz, map_add, mul_add])
  refine ⟨d, z, hd, fun i j => ?_⟩
  apply Int.cast_injective (α := ℚ)
  show ((zf i _ : ℤ) : ℚ) = _
  rw [hz, hh, Finsupp.single_apply]
  by_cases hij : i = j
  · subst hij; simp
  · simp [hij, Ne.symm hij]

private theorem exists_injective_linearMap {Q : Type v} [AddCommMonoid Q] {ι : Type w}
    [DecidableEq ι] (θ : (ι →₀ ℕ) →+ Q)
    (hθ : Function.Injective (lift ((of (M := Q)).comp θ))) :
    ∃ ψ : (ι →₀ ℤ) →ₗ[ℤ] Algebra.GrothendieckAddGroup Q, Function.Injective ψ ∧
      ∀ i, ψ (Finsupp.single i 1) = of (θ (Finsupp.single i 1)) := by
  let ψ : (ι →₀ ℤ) →ₗ[ℤ] Algebra.GrothendieckAddGroup Q :=
    Finsupp.linearCombination ℤ (fun i => of (θ (Finsupp.single i 1)))
  have hψe : ∀ i, ψ (Finsupp.single i 1) = of (θ (Finsupp.single i 1)) := fun i => by
    simp [ψ, Finsupp.linearCombination_single]
  let c : (ι →₀ ℕ) →+ (ι →₀ ℤ) := Finsupp.mapRange.addMonoidHom (Nat.castAddMonoidHom ℤ)
  have hc : ∀ a : ι →₀ ℕ, ψ (c a) = of (θ a) := by
    intro a
    induction a using Finsupp.induction_linear with
    | zero => simp
    | add a b ha hb => simp only [map_add, ha, hb]
    | single i n =>
      have h1 : (Finsupp.single i n : ι →₀ ℕ) = n • Finsupp.single i 1 := by
        simp [Finsupp.smul_single]
      have h2 : c (Finsupp.single i n) = Finsupp.single i (n : ℤ) := by
        simp [c]
      have h3 : (Finsupp.single i (n : ℤ) : ι →₀ ℤ) = n • Finsupp.single i 1 := by
        simp [Finsupp.smul_single]
      rw [h2, h1, h3, map_nsmul, map_nsmul, map_nsmul, hψe]
  refine ⟨ψ, ?_, hψe⟩
  rw [injective_iff_map_eq_zero]
  intro f hf
  let a : ι →₀ ℕ := Finsupp.mapRange Int.toNat rfl f
  let b : ι →₀ ℕ := Finsupp.mapRange Int.toNat rfl (-f)
  have hf' : f = c a - c b := by
    ext i
    simp [c, a, b]
  have h1 : of (θ a) = of (θ b) := by
    have : ψ (c a) = ψ (c b) := by
      rw [← sub_eq_zero, ← map_sub, ← hf', hf]
    rwa [hc, hc] at this
  have h2 : (of a : Algebra.GrothendieckAddGroup (ι →₀ ℕ)) = of b :=
    hθ (by rw [lift_of_apply', lift_of_apply']; exact h1)
  have h3 : a = b := of_injective h2
  rw [hf', h3, sub_self]

private theorem finite_index {Q : Type v} [AddCommMonoid Q] [AddMonoid.FG Q] {ι : Type w}
    (ψ : (ι →₀ ℤ) →ₗ[ℤ] Algebra.GrothendieckAddGroup Q) (hψ : Function.Injective ψ) :
    Finite ι := by
  haveI : Module.Finite ℤ (Algebra.GrothendieckAddGroup Q) :=
    Module.Finite.iff_addGroup_fg.2 (AddGroup.fg_iff_addMonoid_fg.2 inferInstance)
  haveI : Module.Finite ℤ (ι →₀ ℤ) := Module.Finite.equiv (LinearEquiv.ofInjective ψ hψ).symm
  exact Module.Finite.finite_basis (Finsupp.basisSingleOne : Module.Basis ι ℤ (ι →₀ ℤ))

end aux

/-- **A character through prescribed units.** Let `Q` be a finitely generated commutative monoid,
`θ : ℕ^ι → Q` a homomorphism with `θᵍᵖ` injective, `R` a `ℚ`-algebra and `ε : ι → Rˣ`. Then
there are a finite, étale, faithfully flat `R`-algebra `R'` and a homomorphism `λ : Qᵍᵖ → R'ˣ`
with `λ(θ(e_i)) = ε_i` for all `i`. -/
@[mmp "lem_tzn1_base_change_chart_unit_character"]
public theorem exists_finite_etale_faithfullyFlat_character_eq {Q : Type v} [AddCommMonoid Q]
    [AddMonoid.FG Q] {ι : Type w} (θ : (ι →₀ ℕ) →+ Q)
    (hθ : Function.Injective (Algebra.GrothendieckAddGroup.lift
      ((Algebra.GrothendieckAddGroup.of (M := Q)).comp θ)))
    (R : Type u) [CommRing R] [Algebra ℚ R] (ε : ι → Rˣ) :
    ∃ (R' : Type u) (_ : CommRing R') (_ : Algebra R R'),
      Module.Finite R R' ∧ Algebra.Etale R R' ∧ Module.FaithfullyFlat R R' ∧
      ∃ χ : Multiplicative (Algebra.GrothendieckAddGroup Q) →* R'ˣ, ∀ i : ι,
        χ (Multiplicative.ofAdd (Algebra.GrothendieckAddGroup.of (θ (Finsupp.single i 1)))) =
          Units.map (algebraMap R R').toMonoidHom (ε i) := by
  classical
  obtain ⟨ψ, hψ, hψe⟩ := exists_injective_linearMap θ hθ
  haveI : Module.Finite ℤ (Algebra.GrothendieckAddGroup Q) :=
    Module.Finite.iff_addGroup_fg.2 (AddGroup.fg_iff_addMonoid_fg.2 inferInstance)
  haveI : Finite ι := finite_index ψ hψ
  haveI : Fintype ι := Fintype.ofFinite ι
  obtain ⟨d, z, hd, hz⟩ := exists_int_functionals ψ hψ
  have hdR : IsUnit (d : R) := by
    have h1 : (d : R) = algebraMap ℚ R d := by simp
    rw [h1]
    exact (Ne.isUnit (by exact_mod_cast hd : (d : ℚ) ≠ 0)).map _
  obtain ⟨n, ⟨e⟩⟩ := Finite.exists_equiv_fin ι
  let ε' : Fin n → Rˣ := fun k => ε (e.symm k)
  obtain ⟨hf, het, hff⟩ :=
    finite_etale_faithfullyFlat_mvPolynomial_quotient_X_pow_sub_C hdR ε'
  let A := MvPolynomial (Fin n) R ⧸
    Ideal.span (Set.range fun k => (MvPolynomial.X k) ^ d - MvPolynomial.C (ε' k : R))
  refine ⟨A, inferInstance, inferInstance, hf, het, hff, ?_⟩
  have hpow : ∀ k : Fin n, (Ideal.Quotient.mk _ (MvPolynomial.X k) : A) ^ d =
      algebraMap R A (ε' k : R) := by
    intro k
    rw [← map_pow]
    exact Ideal.Quotient.eq.2 (Ideal.subset_span ⟨k, rfl⟩)
  have hunit : ∀ k : Fin n, IsUnit (Ideal.Quotient.mk _ (MvPolynomial.X k) : A) := fun k =>
    (isUnit_pow_iff hd).1 (by rw [hpow]; exact (ε' k).isUnit.map _)
  let u : Fin n → Aˣ := fun k => (hunit k).unit
  have hu : ∀ k, u k ^ d = Units.map (algebraMap R A).toMonoidHom (ε' k) := by
    intro k
    ext
    simp [u, hpow]
  let χ : Multiplicative (Algebra.GrothendieckAddGroup Q) →* Aˣ :=
    ∏ i : ι, (zpowersHom Aˣ (u (e i))).comp (AddMonoidHom.toMultiplicative (z i))
  refine ⟨χ, fun i => ?_⟩
  rw [← hψe i]
  simp only [χ, MonoidHom.finset_prod_apply, MonoidHom.comp_apply]
  rw [Finset.prod_eq_single i]
  · simp only [AddMonoidHom.toMultiplicative_apply_apply, toAdd_ofAdd, zpowersHom_apply, hz,
      if_true, ofAdd_toAdd]
    rw [zpow_natCast, hu]
    simp [ε']
  · intro j _ hji
    simp [hz, hji]
  · simp

end MMP
