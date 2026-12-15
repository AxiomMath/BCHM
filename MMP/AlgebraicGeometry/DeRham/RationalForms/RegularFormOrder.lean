module
public import Mathlib
public import MMP.Attr
public import MMP.AlgebraicGeometry.Singularities.Basic

/-!
# Orders of regular top forms along divisors with a larger local ring

Let `V` and `Y` be integral schemes over a field `k` whose function fields are identified,
`k(V) → k(Y)`, let `z ∈ V`, and let `E ⊆ Y` be a prime divisor whose local ring contains that
of `z`: `𝒪_{V,z} ⊆ 𝒪_{Y,E}` inside `k(Y)`. If a rational `n`-form `α` on `V` is regular at `z`,
that is, comes from `Ω^n_{𝒪_{V,z}/k}`, then its order along `E` is nonnegative:
`coeff_E div_Y(α) = ord_E(α) ≥ 0`.

Indeed `Ω^n_{𝒪_{V,z}/k}` is spanned by the forms `a dz_1 ∧ ⋯ ∧ dz_n` with `a, z_i ∈ 𝒪_{V,z}`, all
of which lie in `𝒪_{Y,E}`, so the image of `α` in `Ω^n_{k(Y)/k}` comes from `Ω^n_{𝒪_{Y,E}/k}`; its
coefficient along a generator of `Ω^n_{𝒪_{Y,E}/k}` then lies in `𝒪_{Y,E}`.

## Main results

* `Mori.PrimeDivisor.ordForm_topFormsMap_nonneg`: `ord_E(α) ≥ 0` for a rational top form `α`
  regular at a point `z` with `𝒪_{V,z} ⊆ 𝒪_{Y,E}`.

## Implementation notes

The identification `k(V) = k(Y)` is an arbitrary `k`-algebra map `k(V) → k(Y)` (an `Algebra`
instance with the scalar tower over `k`), and the form on `Y` is the image of `α` under the induced
map `Ω^n_{k(V)/k} → Ω^n_{k(Y)/k}`. [Ambro2004] assumes `V` and `Y` normal complex varieties, `V`
smooth at `z` and `n = dim V`; the proof of `ordForm_topFormsMap_nonneg` uses none of this.
Smoothness at `z` makes `Ω^n_{V,z}` free of rank one, so that regularity at `z` is membership in
`𝒪_{V,z}`-multiples of a generator; here regularity is membership in the image of `Ω^n_{𝒪_{V,z}/k}`
in `Ω^n_{k(V)/k}` directly. The coefficient of `E` in `div_Y(α)` is `Mori.PrimeDivisor.ordForm`
(`Mori.coeff_topFormDivisor`), which is stated without the finiteness hypotheses that
`Mori.topFormDivisor` needs.

## References

* [F. Ambro, *Shokurov's boundary property*][Ambro2004], §2
-/

open CategoryTheory AlgebraicGeometry
open scoped TensorProduct

universe u

namespace MMP.Mori

/-- The order along a prime divisor of an element of its local ring is nonnegative. -/
private theorem ord_algebraMap_nonneg {Y : Scheme.{u}} [IsIntegral Y] [IsLocallyNoetherian Y]
    (E : PrimeDivisor Y) (a : E.localRing) :
    0 ≤ Y.ord (algebraMap E.localRing Y.functionField a) E.genericPoint := by
  by_cases ha : a = 0
  · simp [ha]
  have hz := E.coheight_genericPoint
  have hne : algebraMap E.localRing Y.functionField a ≠ 0 :=
    (map_ne_zero_iff _ (IsFractionRing.injective _ _)).mpr ha
  rw [Scheme.le_ord_iff hz hne]
  have : Ring.KrullDimLE 1 E.localRing := krullDimLE_of_coheight_le hz.le
  exact Ring.ordFrac_ge_one_of_ne_zero ha

/-- The coordinate of the `1`-canonical form `c • σ̄` along `σ̄` is `c`. -/
private theorem formCoeff_tprod_smul {k : Type*} [Field k] {A K : Type*} [CommRing A]
    [Algebra k A] [Field K] [Algebra k K] [Algebra A K] [IsScalarTower k A K] [IsFractionRing A K]
    {n : ℕ} {σ : ⋀[A]^n Ω[A⁄k]} (hσ : Submodule.span A {σ} = ⊤)
    (h0 : topFormsMap k A K n σ ≠ 0) (c : K) :
    formCoeff (m := 1) A hσ h0
      (PiTensorProduct.tprod K (fun _ : Fin 1 => c • topFormsMap k A K n σ) :
        ⨂[K]^1 (⋀[K]^n Ω[K⁄k])) = c := by
  have h1 : (PiTensorProduct.tprod K (fun _ : Fin 1 => c • topFormsMap k A K n σ) :
        ⨂[K]^1 (⋀[K]^n Ω[K⁄k])) =
      c • ZTensorPower.basis (topFormsBasis A hσ h0) 1 () := by
    change _ = c • ((ZTensorPower.basis (topFormsBasis A hσ h0) (.ofNat 1) () :
      ⨂[K]^1 (⋀[K]^n Ω[K⁄k])))
    rw [ZTensorPower.basis_ofNat, topFormsBasis_apply]
    have e := tprod_const_smul (n := 1) c (topFormsMap k A K n σ)
    rw [pow_one] at e
    exact e
  change (ZTensorPower.basis (topFormsBasis A hσ h0) 1).repr
    (PiTensorProduct.tprod K (fun _ : Fin 1 => c • topFormsMap k A K n σ) :
        ⨂[K]^1 (⋀[K]^n Ω[K⁄k])) () = c
  rw [h1]
  simp

/-- If the image of `B` in `L` lies in the image of `A`, every form in the image of
`Ω^n_{B/k}` in `Ω^n_{L/k}` lies in the image of `Ω^n_{A/k}`. -/
private theorem exists_topFormsMap_eq {k : Type*} [CommRing k] {B A K L : Type*} [CommRing B]
    [CommRing A] [CommRing K] [CommRing L] [Algebra k B] [Algebra k A] [Algebra k K]
    [Algebra k L] [Algebra B K] [IsScalarTower k B K] [Algebra K L] [IsScalarTower k K L]
    [Algebra A L] [IsScalarTower k A L]
    (hzE : ∀ f : B, algebraMap K L (algebraMap B K f) ∈ Set.range (algebraMap A L)) {n : ℕ}
    (β : ⋀[B]^n Ω[B⁄k]) :
    ∃ γ : ⋀[A]^n Ω[A⁄k], topFormsMap k A L n γ = topFormsMap k K L n (topFormsMap k B K n β) := by
  have hβ : β ∈ Submodule.span B (exteriorPower.ιMulti B n ''
      {a : Fin n → Ω[B⁄k] | Set.range a ⊆ Set.range (KaehlerDifferential.D k B)}) := by
    rw [exteriorPower.ιMulti_span_of_span B n _ (KaehlerDifferential.span_range_derivation k B)]
    trivial
  induction hβ using Submodule.span_induction with
  | mem x hx =>
    obtain ⟨v, hv, rfl⟩ := hx
    have : ∀ i, ∃ x : B, KaehlerDifferential.D k B x = v i := fun i => hv (Set.mem_range_self i)
    choose x hx using this
    have : ∀ i, ∃ a : A, algebraMap A L a = algebraMap K L (algebraMap B K (x i)) :=
      fun i => hzE (x i)
    choose a ha using this
    refine ⟨exteriorPower.ιMulti A n (fun i => KaehlerDifferential.D k A (a i)), ?_⟩
    have hv' : v = fun i => KaehlerDifferential.D k B (x i) := funext fun i => (hx i).symm
    subst hv'
    simp only [topFormsMap_ιMulti, KaehlerDifferential.map_D, ha]
  | zero => exact ⟨0, by simp⟩
  | add x y _ _ hx hy =>
    obtain ⟨γ, hγ⟩ := hx
    obtain ⟨γ', hγ'⟩ := hy
    exact ⟨γ + γ', by rw [map_add, hγ, hγ', map_add, map_add]⟩
  | smul c x _ hx =>
    obtain ⟨γ, hγ⟩ := hx
    obtain ⟨a, ha⟩ := hzE c
    refine ⟨a • γ, ?_⟩
    rw [map_smul, map_smul, ← algebraMap_smul K c, map_smul, hγ, ← algebraMap_smul L a, ha,
      ← algebraMap_smul L (algebraMap B K c)]

/-- **Orders of regular top forms.** Let `V` and `Y` be integral schemes over `k` with a
`k`-algebra map `k(V) → k(Y)`, `z ∈ V`, and `E` a prime divisor of `Y` with `𝒪_{V,z} ⊆ 𝒪_{Y,E}`.
If the rational `n`-form `α` on `V` is regular at `z`, i.e. lies in the image of
`Ω^n_{𝒪_{V,z}/k}`, then the order along `E` of its image in `Ω^n_{k(Y)/k}` — the coefficient of
`E` in `div_Y(α)` — is nonnegative. -/
@[mmp "lem_msp_regular_form_order"]
public theorem PrimeDivisor.ordForm_topFormsMap_nonneg {k : Type u} [Field k] {V Y : Scheme.{u}}
    [IsIntegral V] [IsIntegral Y] [IsLocallyNoetherian Y]
    (sV : V ⟶ Spec (.of k)) (sY : Y ⟶ Spec (.of k)) [Algebra V.functionField Y.functionField]
    (hk : letI := functionFieldAlgebra sV
      letI := functionFieldAlgebra sY
      IsScalarTower k V.functionField Y.functionField)
    {z : V} (E : PrimeDivisor Y)
    (hzE : ∀ f : V.presheaf.stalk z, algebraMap V.functionField Y.functionField
      (algebraMap (V.presheaf.stalk z) V.functionField f) ∈
        Set.range (algebraMap E.localRing Y.functionField))
    {n : ℕ} (α : RationalTopForms sV n)
    (hα : letI := stalkAlgebra sV z
      letI := functionFieldAlgebra sV
      haveI := isScalarTower_stalk_functionField sV z
      α ∈ Set.range (topFormsMap k (V.presheaf.stalk z) V.functionField n)) :
    letI := functionFieldAlgebra sV
    letI := functionFieldAlgebra sY
    haveI := hk
    0 ≤ E.ordForm (RationalTopForms.toPluriForms sY
      (topFormsMap k V.functionField Y.functionField n α)) := by
  classical
  letI := stalkAlgebra sY E.genericPoint
  letI := stalkAlgebra sV z
  letI := functionFieldAlgebra sV
  letI := functionFieldAlgebra sY
  haveI := hk
  haveI := isScalarTower_stalk_functionField sY E.genericPoint
  haveI := isScalarTower_stalk_functionField sV z
  obtain ⟨β, rfl⟩ := hα
  obtain ⟨γ, hγ⟩ := exists_topFormsMap_eq (k := k) (A := E.localRing) hzE β
  by_cases h : ∃ σ : ⋀[E.localRing]^n Ω[E.localRing⁄k], Submodule.span E.localRing {σ} = ⊤ ∧
      topFormsMap k E.localRing Y.functionField n σ ≠ 0
  · obtain ⟨σ, hσ, h0⟩ := h
    obtain ⟨a, rfl⟩ := Submodule.mem_span_singleton.mp (hσ ▸ Submodule.mem_top (x := γ))
    have hτ : topFormsMap k V.functionField Y.functionField n
        (topFormsMap k (V.presheaf.stalk z) V.functionField n β) =
        algebraMap E.localRing Y.functionField a • topFormsMap k E.localRing Y.functionField n σ := by
      rw [← hγ, map_smul, algebraMap_smul]
    have key : E.ordForm (RationalTopForms.toPluriForms sY
        (topFormsMap k V.functionField Y.functionField n
          (topFormsMap k (V.presheaf.stalk z) V.functionField n β))) =
        Y.ord (algebraMap E.localRing Y.functionField a) E.genericPoint := by
      rw [PrimeDivisor.ordForm_eq E _ hσ h0]
      congr 1
      rw [hτ]
      exact formCoeff_tprod_smul hσ h0 _
    exact key ▸ ord_algebraMap_nonneg E a
  · have : E.ordForm (RationalTopForms.toPluriForms sY
        (topFormsMap k V.functionField Y.functionField n
          (topFormsMap k (V.presheaf.stalk z) V.functionField n β))) = 0 := by
      unfold PrimeDivisor.ordForm ordAt
      exact dif_neg h
    exact this ▸ le_rfl

end MMP.Mori
