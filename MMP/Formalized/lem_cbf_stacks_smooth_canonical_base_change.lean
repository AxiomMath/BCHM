module
public import Mathlib
public import MMP.Attr
public import MMP.Formalized.lem_cbf_stacks_smooth_base_change_dominant
public import MMP.AlgebraicGeometry.Divisor.Pullback
public import MMP.AlgebraicGeometry.Singularities.Discrepancy.Basic
public import MMP.AlgebraicGeometry.Singularities.DiscrepancyProperties
public import MMP.AlgebraicGeometry.Resolution.Surface.NegativeDefinite
public import MMP.AlgebraicGeometry.Divisor.Canonical.TopFormGenerator
public import MMP.AlgebraicGeometry.Divisor.FloorSectionsExceptionalPullback
public import MMP.AlgebraicGeometry.Divisor.PullbackExistence
public import MMP.AlgebraicGeometry.Singularities.Discrepancy.Uniqueness
public import MMP.AlgebraicGeometry.Singularities.LocalGenerator

/-!
# Canonical divisors under smooth base change

Let `p : V ⟶ T` be a smooth morphism of smooth varieties over a field `k`, `α : T' ⟶ T` a
dominant morphism from a smooth variety with `dim T' = dim T`, and suppose that
`V' = V ×_T T'` is a variety, with projections `pr : V' ⟶ V` (dominant,
`isDominant_pullbackFst_of_isOpenMap`) and `p' : V' ⟶ T'`. For a non-zero rational top form `Ω`
on `V` and a rational top form `ω` on `T` with `α^*ω ≠ 0`,
`div_{V'}(pr^*Ω) = pr^* div_V(Ω) + p'^*(div_{T'}(α^*ω) - α^* div_T(ω))`, the pull-backs of
divisors being pull-backs of Cartier divisors (`Mori.Divisor.pullback`).

## Main results

* `Mori.divisorOfForm_pullbackRationalPluriForms_pullbackFst`: the divisor of the pull-back
  `pr^*Ω` is `pr^* div_V(Ω) + p'^*(div_{T'}(α^*ω) - α^* div_T(ω))`.

## Implementation notes

The variety structures are composites: with `sT : T ⟶ Spec k` the structure morphism of `T`, the
schemes `V`, `T'` and `V'` lie over `Spec k` through `p ≫ sT`, `α ≫ sT` and
`pullback.fst p α ≫ p ≫ sT`, so that the pull-backs of forms `Mori.pullbackRationalPluriForms`
along `α` and `pr` are defined. The forms are top forms: `Ω` has degree `n = dim V` and `ω` degree
`l = dim T`, and `dim T' = l`, so that `α^*ω` is a top form on `T'` (that is, `α` is generically
finite, so that `div_{T'}(α^*ω)` is the divisor of a top form). Over `ℂ` a dominant generically
finite morphism induces a separable extension of function fields, so `α^*ω ≠ 0` for `ω ≠ 0`; over
an arbitrary field this non-vanishing is assumed, in place of characteristic zero.

The local Noetherianity, quasi-compactness and normality of `V`, `T`, `T'` and `V'` are instance
arguments, as `Mori.divisorOfForm` and `Mori.Divisor.IsPullback` require; they hold for smooth
varieties. Smoothness of `V'` follows from that of `p` and `T'` and is not assumed. Smoothness of
`V` and `T'` makes every divisor Cartier (`Threefold.Resolution.isCartier_of_isSmoothScheme`),
and the dominance of `pr`, `α` and `p'` (the last because the smooth `p'` is open, with
irreducible target) shows that the generic point of each irreducible component of the source maps
outside the support of the divisor pulled back, as the pull-back requires
(`Flips.map_componentGenericPoint_notMem_supp_of_isDominant`).

## References

* [Stacks Project, Tags 02K4, 01UV][stacks]
-/

open AlgebraicGeometry CategoryTheory Limits

noncomputable section

namespace MMP.Mori

universe u

set_option maxHeartbeats 8000000 in
/-- **Canonical divisors under smooth base change.** Let `p : V ⟶ T` be a smooth morphism of
smooth varieties over `k`, `α : T' ⟶ T` a dominant morphism from a smooth variety of the same
dimension `l` as `T`, with `V' = V ×_T T'` a variety, `pr = pullback.fst p α` and
`p' = pullback.snd p α`. For a non-zero rational `n`-form `Ω` on `V` (`n = dim V`) and a rational
`l`-form `ω` on `T` with `α^*ω ≠ 0`,
`div_{V'}(pr^*Ω) = pr^* div_V(Ω) + p'^*(div_{T'}(α^*ω) - α^* div_T(ω))`. -/
@[mmp "lem_cbf_stacks_smooth_canonical_base_change"]
public theorem divisorOfForm_pullbackRationalPluriForms_pullbackFst {k : Type u} [Field k]
    {V T T' : Scheme.{u}} (sT : T ⟶ Spec (.of k)) (p : V ⟶ T) (α : T' ⟶ T) [Smooth p]
    [IsDominant α]
    [IsVariety k sT] [IsLocallyNoetherian T] [CompactSpace T] [IsNormal T]
    [IsVariety k (p ≫ sT)] [IsLocallyNoetherian V] [CompactSpace V] [IsNormal V]
    [IsVariety k (α ≫ sT)] [IsLocallyNoetherian T'] [CompactSpace T'] [IsNormal T']
    [IsVariety k (pullback.fst p α ≫ p ≫ sT)] [IsLocallyNoetherian (pullback p α : Scheme)]
    [CompactSpace (pullback p α : Scheme)] [IsNormal (pullback p α : Scheme)]
    (hT : IsSmoothScheme sT) (hV : IsSmoothScheme (p ≫ sT)) (hT' : IsSmoothScheme (α ≫ sT))
    {n l : ℕ} (hn : topologicalKrullDim V = n) (hl : topologicalKrullDim T = l)
    (hl' : topologicalKrullDim T' = l)
    (Ω : RationalPluriForms (p ≫ sT) n 1) (hΩ : Ω ≠ 0)
    (ω : RationalPluriForms sT l 1) (hαω : pullbackRationalPluriForms sT α ω ≠ 0) :
    haveI : IsDominant (pullback.fst p α) := isDominant_pullbackFst_of_isOpenMap p α
      (@Scheme.Hom.isOpenMap _ _ p (UniversallyOpen.of_flat p))
    haveI : IsDominant (pullback.snd p α) :=
      ⟨(@Scheme.Hom.isOpenMap _ _ (pullback.snd p α)
        (UniversallyOpen.of_flat _)).isOpen_range.dense (Set.range_nonempty _)⟩
    divisorOfForm (pullbackRationalPluriForms (p ≫ sT) (pullback.fst p α) Ω) =
      (divisorOfForm Ω).pullback (Threefold.Resolution.isCartier_of_isSmoothScheme hV _)
          (Flips.map_componentGenericPoint_notMem_supp_of_isDominant (pullback.fst p α) _) +
        (divisorOfForm (pullbackRationalPluriForms sT α ω) -
            (divisorOfForm ω).pullback (Threefold.Resolution.isCartier_of_isSmoothScheme hT _)
              (Flips.map_componentGenericPoint_notMem_supp_of_isDominant α _)).pullback
          (Threefold.Resolution.isCartier_of_isSmoothScheme hT' _)
          (Flips.map_componentGenericPoint_notMem_supp_of_isDominant (pullback.snd p α) _) := by
  /- ### Exterior algebra -/
  -- If `v : Fin n → M` spans `M` then `v₁ ∧ ⋯ ∧ vₙ` spans `⋀^n M`.
  have cbf_span_ιMulti {S M : Type u} [CommRing S] [AddCommGroup M] [Module S M] {n : ℕ}
      {v : Fin n → M} (hv : Submodule.span S (Set.range v) = ⊤) :
      Submodule.span S {exteriorPower.ιMulti S n v} = ⊤ := by
    rw [eq_top_iff, ← exteriorPower.ιMulti_span_of_span S n M hv, Submodule.span_le]
    rintro - ⟨w, hw, rfl⟩
    have hw' : ∀ i, ∃ j, v j = w i := fun i => hw (Set.mem_range_self i)
    choose f hf using hw'
    have hwf : w = v ∘ f := funext fun i => (hf i).symm
    subst hwf
    by_cases hinj : Function.Injective f
    · have hbij : Function.Bijective f := Finite.injective_iff_bijective.mp hinj
      have h := (exteriorPower.ιMulti S n (M := M)).map_perm v (Equiv.ofBijective f hbij)
      have hc : v ∘ ⇑(Equiv.ofBijective f hbij) = v ∘ f := rfl
      rw [hc] at h
      rw [SetLike.mem_coe, h, Units.smul_def]
      exact zsmul_mem (Submodule.mem_span_singleton_self _) _
    · obtain ⟨i, j, hij, hne⟩ : ∃ i j, f i = f j ∧ i ≠ j := by
        by_contra hcon
        push Not at hcon
        exact hinj hcon
      rw [SetLike.mem_coe, (exteriorPower.ιMulti S n).map_eq_zero_of_eq (v ∘ f)
        (congrArg v hij) hne]
      exact zero_mem _
  have cbf_append_update {γ : Type u} {d l : ℕ} [DecidableEq (Fin l)]
      [DecidableEq (Fin (d + l))] (u : Fin d → γ) (w : Fin l → γ) (i : Fin l) (x : γ) :
      Fin.append u (Function.update w i x) =
        Function.update (Fin.append u w) (Fin.natAdd d i) x := by
    ext j
    refine Fin.addCases (fun j => ?_) (fun j => ?_) j
    · have hne : (Fin.castAdd l j : Fin (d + l)) ≠ Fin.natAdd d i := by
        intro h
        have h1 := congrArg Fin.val h
        have := j.isLt
        simp at h1
        omega
      rw [Fin.append_left, Function.update_of_ne hne, Fin.append_left]
    · rw [Fin.append_right]
      by_cases h : j = i
      · subst h
        simp
      · rw [Function.update_of_ne h,
          Function.update_of_ne (fun h' => h (Fin.ext (by simpa using congrArg Fin.val h'))),
          Fin.append_right]
  -- If `w₁ ∧ ⋯ ∧ w_l = c (θ₁ ∧ ⋯ ∧ θ_l)` over `S`, then for an `S`-linear `f : N → M` into an
  -- `S'`-module, `u ∧ f(w) = c (u ∧ f(θ))` over `S'`.
  have cbf_ιMulti_append_eq_smul {S S' M N : Type u} [CommRing S] [AddCommGroup M] [Module S M]
      [CommRing S'] [Algebra S S'] [Module S' M] [IsScalarTower S S' M] [AddCommGroup N]
      [Module S N] {d l : ℕ} (u : Fin d → M) (f : N →ₗ[S] M) {w θ : Fin l → N} {c : S}
      (h : exteriorPower.ιMulti S l w = c • exteriorPower.ιMulti S l θ) :
      exteriorPower.ιMulti S' (d + l) (Fin.append u (f ∘ w)) =
        algebraMap S S' c • exteriorPower.ιMulti S' (d + l) (Fin.append u (f ∘ θ)) := by
    let g1 : M [⋀^Fin l]→ₗ[S'] ⋀[S']^(d + l) M :=
      { toFun w := exteriorPower.ιMulti S' (d + l) (Fin.append u w)
        map_update_add' w i x y := by
          simp only [cbf_append_update]
          exact (exteriorPower.ιMulti S' (d + l)).map_update_add _ _ _ _
        map_update_smul' w i c x := by
          simp only [cbf_append_update]
          exact (exteriorPower.ιMulti S' (d + l)).map_update_smul _ _ _ _
        map_eq_zero_of_eq' w i j h hij := by
          refine (exteriorPower.ιMulti S' (d + l)).map_eq_zero_of_eq _
            (i := Fin.natAdd d i) (j := Fin.natAdd d j) ?_ ?_
          · simp [Fin.append_right, h]
          · intro h'
            exact hij (Fin.ext (by simpa using congrArg Fin.val h')) }
    let g0 : M [⋀^Fin l]→ₗ[S] ⋀[S']^(d + l) M :=
      { (g1.toMultilinearMap.restrictScalars S) with
        map_eq_zero_of_eq' := fun v i j h hij => g1.map_eq_zero_of_eq v h hij }
    let g := g0.compLinearMap f
    have key : ∀ v : Fin l → N, exteriorPower.alternatingMapLinearEquiv g
        (exteriorPower.ιMulti S l v) = exteriorPower.ιMulti S' (d + l) (Fin.append u (f ∘ v)) :=
      fun v => by
        rw [exteriorPower.alternatingMapLinearEquiv_apply_ιMulti]
        rfl
    rw [← key, ← key, h, map_smul, algebraMap_smul]
  have cbf_span_map_fractionRing {A K : Type u} [CommRing A] [IsDomain A] [Algebra k A]
      [Field K] [Algebra k K] [Algebra A K] [IsScalarTower k A K] [IsFractionRing A K] {n : ℕ}
      {v : Fin n → Ω[A⁄k]} (hv : Submodule.span A (Set.range v) = ⊤) :
      Submodule.span K (Set.range fun i => KaehlerDifferential.map k k A K (v i)) = ⊤ := by
    have := span_eq_top_of_isLocalizedModule K (nonZeroDivisors A)
      (KaehlerDifferential.map k k A K) hv
    rw [← Set.range_comp] at this
    exact this
  -- A spanning family of `n` differentials, with `n ≤ dim Ω_{K/k}`, gives a generator of
  -- `Ω^n_{A/k}` with nonzero image in `Ω^n_{K/k}`.
  have cbf_gen_of_span {A K : Type u} [CommRing A] [IsDomain A] [Algebra k A]
      [Field K] [Algebra k K] [Algebra A K] [IsScalarTower k A K] [IsFractionRing A K] {n : ℕ}
      {v : Fin n → Ω[A⁄k]} (hv : Submodule.span A (Set.range v) = ⊤)
      (hn : n ≤ Module.finrank K Ω[K⁄k]) :
      Submodule.span A {exteriorPower.ιMulti A n v} = ⊤ ∧
        topFormsMap k A K n (exteriorPower.ιMulti A n v) ≠ 0 := by
    classical
    have hK := cbf_span_map_fractionRing (K := K) hv
    have hfin : Module.Finite K Ω[K⁄k] :=
      ⟨⟨Finset.univ.image fun i => KaehlerDifferential.map k k A K (v i), by
        rw [Finset.coe_image, Finset.coe_univ, Set.image_univ]
        exact hK⟩⟩
    have hle : Module.finrank K Ω[K⁄k] ≤ n := by
      have := finrank_range_le_card (R := K) (b := fun i => KaehlerDifferential.map k k A K (v i))
      rwa [Set.finrank, hK, finrank_top, Fintype.card_fin] at this
    have := nontrivial_exteriorPower_of_finrank_eq k K (le_antisymm hle hn)
    have hσ := cbf_span_ιMulti hv
    exact ⟨hσ, topFormsMap_ne_zero_of_span_eq_top hσ⟩
  /- ### Rational forms -/
  -- Rational `1`-canonical forms are top forms: `ω^{⊗1}_K ≃ Ω^d_{K/k}`.
  obtain ⟨cbfE1, hcbfE1⟩ : ∃ E : ∀ (K : Type u) [Field K] [Algebra k K] (d : ℕ),
      PluriForms k K d 1 ≃ₗ[K] ⋀[K]^d Ω[K⁄k],
      ∀ (K : Type u) [Field K] [Algebra k K] (d : ℕ),
        E K d = PiTensorProduct.subsingletonEquiv (R := K)
          (s := fun _ : Fin 1 => ⋀[K]^d Ω[K⁄k]) 0 :=
    ⟨fun K _ _ d => PiTensorProduct.subsingletonEquiv (R := K)
      (s := fun _ : Fin 1 => ⋀[K]^d Ω[K⁄k]) 0, fun _ _ _ _ => rfl⟩
  have cbfE1_basis {K : Type u} [Field K] [Algebra k K] {d : ℕ}
      (b : Module.Basis Unit K (⋀[K]^d Ω[K⁄k])) :
      cbfE1 K d (ZTensorPower.basis b 1 ()) = b () := by
    rw [hcbfE1]
    have h := ZTensorPower.basis_ofNat b 1
    erw [h]
    exact PiTensorProduct.subsingletonEquiv_apply_tprod _ _
  have cbfE1_eq_formCoeff_smul {K A : Type u} [Field K] [Algebra k K] {d : ℕ} [CommRing A]
      [Algebra k A] [Algebra A K] [IsScalarTower k A K] [IsFractionRing A K]
      {σ : ⋀[A]^d Ω[A⁄k]} (hσ : Submodule.span A {σ} = ⊤) (h0 : topFormsMap k A K d σ ≠ 0)
      (τ : PluriForms k K d 1) :
      cbfE1 K d τ = formCoeff A hσ h0 τ • topFormsMap k A K d σ := by
    conv_lhs => rw [← formCoeff_smul_basis hσ h0 τ]
    rw [map_smul, cbfE1_basis, topFormsBasis_apply]
  have cbf_ordAt_eq {K A : Type u} [Field K] [Algebra k K] {d : ℕ} [CommRing A] [Algebra k A]
      [Algebra A K] [IsScalarTower k A K] [IsFractionRing A K] {v : K → ℤ}
      (hmul : ∀ x y : K, x ≠ 0 → y ≠ 0 → v (x * y) = v x + v y)
      (hunit : ∀ a : A, IsUnit a → v (algebraMap A K a) = 0) {σ : ⋀[A]^d Ω[A⁄k]}
      (hσ : Submodule.span A {σ} = ⊤) (h0 : topFormsMap k A K d σ ≠ 0)
      {τ : PluriForms k K d 1} {c : K} (hc : cbfE1 K d τ = c • topFormsMap k A K d σ) :
      ordAt A v τ = v c := by
    rw [ordAt_eq hmul hunit hσ h0]
    congr 1
    rw [cbfE1_eq_formCoeff_smul hσ h0] at hc
    exact smul_left_injective K h0 hc
  have cbfE1_pullbackForms {K K' : Type u} [Field K] [Algebra k K] {d : ℕ} [Field K']
      [Algebra k K'] [Algebra K K'] [IsScalarTower k K K'] {ω : ⋀[K]^d Ω[K⁄k]}
      (hω : IsPullbackGenerator K' ω) (τ : PluriForms k K d 1) :
      cbfE1 K' d (pullbackForms (K' := K') 1 τ) = topFormsMap k K K' d (cbfE1 K d τ) := by
    rw [pullbackForms_eq hω, pullbackFormsAlong, LinearEquiv.map_smul, cbfE1_basis,
      basisOfSpanSingleton_apply]
    conv_rhs => rw [← basis_unit_repr_smul
      (ZTensorPower.basis (basisOfSpanSingleton hω.1 hω.ne_zero) 1) τ]
    rw [LinearEquiv.map_smul, cbfE1_basis, basisOfSpanSingleton_apply, LinearMap.map_smul,
      algebraMap_smul]
  have cbf_exists_pullbackGenerator {K K' : Type u} [Field K] [Algebra k K] {d : ℕ} [Field K']
      [Algebra k K'] [Algebra K K'] [IsScalarTower k K K'] {m : ℤ} {τ : PluriForms k K d m}
      (h : pullbackForms (K' := K') m τ ≠ 0) :
      ∃ ω : ⋀[K]^d Ω[K⁄k], IsPullbackGenerator K' ω := by
    by_contra hne
    exact h (by rw [pullbackForms, dif_neg hne])
  /- ### Kähler differentials -/
  have cbf_kaehler_map_map {A A' K : Type u} [CommRing A] [CommRing A'] [CommRing K]
      [Algebra k A] [Algebra k A'] [Algebra k K] [Algebra A A'] [Algebra A' K] [Algebra A K]
      [IsScalarTower k A A'] [IsScalarTower k A' K] [IsScalarTower k A K] [IsScalarTower A A' K]
      (w : Ω[A⁄k]) :
      KaehlerDifferential.map k k A' K (KaehlerDifferential.map k k A A' w) =
        KaehlerDifferential.map k k A K w := by
    have hw : w ∈ Submodule.span A (Set.range (KaehlerDifferential.D k A)) := by
      rw [KaehlerDifferential.span_range_derivation]; trivial
    induction hw using Submodule.span_induction with
    | mem x hx =>
      obtain ⟨a, rfl⟩ := hx
      simp only [KaehlerDifferential.map_D, ← IsScalarTower.algebraMap_apply]
    | zero => simp
    | add x y _ _ hx hy => rw [map_add, map_add, hx, hy, map_add]
    | smul a x _ hx =>
      calc KaehlerDifferential.map k k A' K (KaehlerDifferential.map k k A A' (a • x))
          = KaehlerDifferential.map k k A' K (a • KaehlerDifferential.map k k A A' x) := by
            rw [LinearMap.map_smul]
        _ = KaehlerDifferential.map k k A' K
              (algebraMap A A' a • KaehlerDifferential.map k k A A' x) := by
            rw [algebraMap_smul]
        _ = algebraMap A A' a •
              KaehlerDifferential.map k k A' K (KaehlerDifferential.map k k A A' x) :=
            LinearMap.map_smul _ _ _
        _ = a • KaehlerDifferential.map k k A K x := by rw [algebraMap_smul, hx]
        _ = _ := (LinearMap.map_smul _ _ _).symm
  have cbf_topFormsMap_topFormsMap {A A' K : Type u} [CommRing A] [CommRing A']
      [CommRing K] [Algebra k A] [Algebra k A'] [Algebra k K] [Algebra A A'] [Algebra A' K]
      [Algebra A K] [IsScalarTower k A A'] [IsScalarTower k A' K] [IsScalarTower k A K]
      [IsScalarTower A A' K] {d : ℕ} (ρ : ⋀[A]^d Ω[A⁄k]) :
      topFormsMap k A' K d (topFormsMap k A A' d ρ) = topFormsMap k A K d ρ := by
    have hρ : ρ ∈ Submodule.span A (Set.range (exteriorPower.ιMulti A d (M := Ω[A⁄k]))) := by
      rw [exteriorPower.ιMulti_span]; trivial
    induction hρ using Submodule.span_induction with
    | mem x hx =>
      obtain ⟨v, rfl⟩ := hx
      simp only [topFormsMap_ιMulti, cbf_kaehler_map_map]
    | zero => simp
    | add x y _ _ hx hy => rw [map_add, map_add, hx, hy, map_add]
    | smul a x _ hx =>
      calc topFormsMap k A' K d (topFormsMap k A A' d (a • x))
          = topFormsMap k A' K d (a • topFormsMap k A A' d x) := by rw [LinearMap.map_smul]
        _ = topFormsMap k A' K d (algebraMap A A' a • topFormsMap k A A' d x) := by
            rw [algebraMap_smul]
        _ = algebraMap A A' a • topFormsMap k A' K d (topFormsMap k A A' d x) :=
            LinearMap.map_smul _ _ _
        _ = a • topFormsMap k A K d x := by rw [algebraMap_smul, hx]
        _ = _ := (LinearMap.map_smul _ _ _).symm
  -- The cotangent sequence of a formally smooth local algebra: for `A` local and formally
  -- smooth over `R`, with `Ω_{A/R}` finite, and a basis `ω` of `Ω_{R/k}`, there are
  -- `ζ₁, …, ζ_d` in `Ω_{A/k}` such that `ζ, p^*ω` is a basis of `Ω_{A/k}`.
  open KaehlerDifferential in
  have cbf_exists_append_basis {R A : Type u} [CommRing R] [CommRing A]
      [Algebra k R] [Algebra k A] [Algebra R A] [IsScalarTower k R A] [IsLocalRing A]
      [Algebra.FormallySmooth R A] [Module.Finite A Ω[A⁄R]] {l : ℕ}
      (bω : Module.Basis (Fin l) R Ω[R⁄k]) :
      ∃ (d : ℕ) (ζ : Fin d → Ω[A⁄k]),
        LinearIndependent A (Fin.append ζ fun j => map k k R A (bω j)) ∧
        Submodule.span A (Set.range (Fin.append ζ fun j => map k k R A (bω j))) = ⊤ := by
    classical
    have : Module.Free A Ω[A⁄R] := Module.free_of_flat_of_isLocalRing
    let β := Module.finBasis A Ω[A⁄R]
    have hsurj := map_surjective k R A
    choose ζ hζ using fun i => hsurj (β i)
    have hμ : ∀ j, map k k R A (bω j) = mapBaseChange k R A (1 ⊗ₜ[R] bω j) := fun j => by
      rw [mapBaseChange_tmul, one_smul]
    have hgμ : ∀ j, map k R A A (map k k R A (bω j)) = 0 := fun j => by
      rw [hμ]
      exact (exact_mapBaseChange_map k R A).apply_apply_eq_zero _
    have hinj : Function.Injective (mapBaseChange k R A) := by
      rw [injective_iff_map_eq_zero]
      intro z hz
      obtain ⟨h, rfl⟩ := (Algebra.H1Cotangent.exact_δ_mapBaseChange k R A z).mp hz
      rw [Subsingleton.elim h 0, map_zero]
    refine ⟨_, ζ, ?_, ?_⟩
    · rw [Fintype.linearIndependent_iff]
      intro g hg
      rw [Fin.sum_univ_add] at hg
      simp only [Fin.append_left, Fin.append_right] at hg
      have h1 : ∀ i, g (Fin.castAdd l i) = 0 := by
        have := congrArg (map k R A A) hg
        simp only [map_add, map_sum, map_smul, hζ, hgμ, smul_zero, Finset.sum_const_zero,
          add_zero, map_zero] at this
        exact Fintype.linearIndependent_iff.mp β.linearIndependent _ this
      have h2 : ∀ j, g (Fin.natAdd _ j) = 0 := by
        simp only [h1, zero_smul, Finset.sum_const_zero, zero_add] at hg
        have h3 : mapBaseChange k R A (∑ j, g (Fin.natAdd _ j) • (1 ⊗ₜ[R] bω j)) = 0 := by
          simp only [map_sum, map_smul, mapBaseChange_tmul, one_smul]
          exact hg
        have h0 := hinj (h3.trans (map_zero _).symm)
        have hb := (Algebra.TensorProduct.basis A bω).linearIndependent
        rw [Fintype.linearIndependent_iff] at hb
        exact hb _ (by simpa [Algebra.TensorProduct.basis_apply] using h0)
      intro i
      exact Fin.addCases (fun i => h1 i) (fun j => h2 j) i
    · rw [eq_top_iff]
      rintro m -
      have hm : map k R A A m ∈ Submodule.span A (Set.range β) := by
        rw [β.span_eq]; trivial
      obtain ⟨c, hc⟩ := (Submodule.mem_span_range_iff_exists_fun A).mp hm
      have hm' : map k R A A (m - ∑ i, c i • ζ i) = 0 := by
        simp only [map_sub, map_sum, map_smul, hζ, hc, sub_self]
      have hz' : ∀ z, mapBaseChange k R A z ∈ Submodule.span A
          (Set.range (Fin.append ζ fun j => map k k R A (bω j))) := by
        intro z
        induction z using TensorProduct.induction_on with
        | zero => simp
        | tmul a w =>
          rw [mapBaseChange_tmul]
          refine Submodule.smul_mem _ _ ?_
          have hw : w ∈ Submodule.span R (Set.range bω) := by rw [bω.span_eq]; trivial
          induction hw using Submodule.span_induction with
          | mem x hx =>
            obtain ⟨j, rfl⟩ := hx
            exact Submodule.subset_span ⟨Fin.natAdd _ j, by simp⟩
          | zero => simp
          | add x y _ _ hx hy => rw [map_add]; exact add_mem hx hy
          | smul r x _ hx =>
            rw [LinearMap.map_smul, ← algebraMap_smul A r]
            exact Submodule.smul_mem _ _ hx
        | add x y hx hy => rw [map_add]; exact add_mem hx hy
      obtain ⟨z, hz⟩ := (exact_mapBaseChange_map k R A (m - ∑ i, c i • ζ i)).mp hm'
      have hmm : m = (m - ∑ i, c i • ζ i) + ∑ i, c i • ζ i := by abel
      rw [hmm, ← hz]
      exact add_mem (hz' z) (Submodule.sum_mem _ fun i _ =>
        Submodule.smul_mem _ _ (Submodule.subset_span ⟨Fin.castAdd _ i, by simp⟩))
  -- Differentials of a base change: let `B` be a localization of `A ⊗_R R'`. If `ζ, f^*ω`
  -- spans `Ω_{A/k}` and `θ` spans `Ω_{R'/k}`, then the images of `ζ` and `θ` span `Ω_{B/k}`.
  open KaehlerDifferential in
  have cbf_span_baseChange {R A R' B : Type u} [CommRing R] [CommRing A] [CommRing R']
      [CommRing B] [Algebra k R] [Algebra k A] [Algebra k R'] [Algebra k B] [Algebra R A]
      [Algebra R R'] [Algebra A B] [Algebra R' B] [Algebra R B]
      [IsScalarTower k R A] [IsScalarTower k R R'] [IsScalarTower k A B] [IsScalarTower k R' B]
      [IsScalarTower k R B] [IsScalarTower R A B] [IsScalarTower R R' B]
      (φ : TensorProduct R A R' →+* B)
      (hφa : φ.comp Algebra.TensorProduct.includeLeftRingHom = algebraMap A B)
      (hφb : φ.comp Algebra.TensorProduct.includeRight.toRingHom = algebraMap R' B)
      (M : Submonoid (TensorProduct R A R')) (hM : @IsLocalization _ _ M B _ φ.toAlgebra)
      {d l : ℕ} (ζ : Fin d → Ω[A⁄k]) (ω : Fin l → Ω[R⁄k]) (θ : Fin l → Ω[R'⁄k])
      (hA : Submodule.span A (Set.range (Fin.append ζ fun j => map k k R A (ω j))) = ⊤)
      (hθ : Submodule.span R' (Set.range θ) = ⊤) :
      Submodule.span B (Set.range (Fin.append (fun i => map k k A B (ζ i))
        (fun j => map k k R' B (θ j)))) = ⊤ := by
    letI := φ.toAlgebra
    set N := Submodule.span B (Set.range (Fin.append (fun i => map k k A B (ζ i))
        (fun j => map k k R' B (θ j))))
    have hR' : ∀ w : Ω[R'⁄k], map k k R' B w ∈ N := by
      intro w
      have hw : w ∈ Submodule.span R' (Set.range θ) := hθ ▸ trivial
      induction hw using Submodule.span_induction with
      | mem x hx =>
        obtain ⟨j, rfl⟩ := hx
        exact Submodule.subset_span ⟨Fin.natAdd d j, by simp⟩
      | zero => simp
      | add x y _ _ hx hy => rw [map_add]; exact add_mem hx hy
      | smul r x _ hx =>
        rw [LinearMap.map_smul, ← algebraMap_smul B r]
        exact Submodule.smul_mem _ _ hx
    have hA' : ∀ w : Ω[A⁄k], map k k A B w ∈ N := by
      intro w
      have hw : w ∈ Submodule.span A (Set.range (Fin.append ζ fun j => map k k R A (ω j))) :=
        hA ▸ trivial
      induction hw using Submodule.span_induction with
      | mem x hx =>
        obtain ⟨i, rfl⟩ := hx
        refine Fin.addCases (fun i => ?_) (fun j => ?_) i
        · rw [Fin.append_left]
          exact Submodule.subset_span ⟨Fin.castAdd l i, by simp⟩
        · rw [Fin.append_right, cbf_kaehler_map_map, ← cbf_kaehler_map_map (A' := R')]
          exact hR' _
      | zero => simp
      | add x y _ _ hx hy => rw [map_add]; exact add_mem hx hy
      | smul r x _ hx =>
        rw [LinearMap.map_smul, ← algebraMap_smul B r]
        exact Submodule.smul_mem _ _ hx
    have hφD : ∀ c : TensorProduct R A R', D k B (φ c) ∈ N := by
      intro c
      induction c using TensorProduct.induction_on with
      | zero => simp
      | tmul a r =>
        have ht : (a ⊗ₜ[R] r : TensorProduct R A R') =
            Algebra.TensorProduct.includeLeftRingHom a *
              Algebra.TensorProduct.includeRight r := by
          simp [Algebra.TensorProduct.tmul_mul_tmul]
        have e1 : φ (Algebra.TensorProduct.includeLeftRingHom a) = algebraMap A B a :=
          RingHom.congr_fun hφa a
        have e2 : φ (Algebra.TensorProduct.includeRight r) = algebraMap R' B r :=
          RingHom.congr_fun hφb r
        rw [ht, map_mul, e1, e2, Derivation.leibniz]
        refine add_mem (Submodule.smul_mem _ _ ?_) (Submodule.smul_mem _ _ ?_)
        · rw [← map_D k k R' B]; exact hR' _
        · rw [← map_D k k A B]; exact hA' _
      | add x y hx hy => rw [map_add, map_add]; exact add_mem hx hy
    have hD : ∀ b : B, D k B b ∈ N := by
      intro b
      obtain ⟨⟨c, m⟩, rfl⟩ := IsLocalization.mk'_surjective M b
      set b := IsLocalization.mk' B c m
      have hb : b * algebraMap _ B (m : TensorProduct R A R') = algebraMap _ B c :=
        IsLocalization.mk'_spec B c m
      have hu : IsUnit (algebraMap _ B (m : TensorProduct R A R')) :=
        IsLocalization.map_units B m
      have hleib := congrArg (D k B) hb
      rw [Derivation.leibniz] at hleib
      have h2 : (hu.unit : B) • D k B b =
          D k B (algebraMap _ B c) - b • D k B (algebraMap _ B (m : TensorProduct R A R')) := by
        rw [IsUnit.unit_spec, ← hleib]; abel
      have h3 : D k B b = (↑hu.unit⁻¹ : B) • ((hu.unit : B) • D k B b) := by
        rw [smul_smul, Units.inv_mul, one_smul]
      rw [h3, h2]
      exact Submodule.smul_mem _ _ (sub_mem (hφD c) (Submodule.smul_mem _ _ (hφD _)))
    rw [eq_top_iff, ← span_range_derivation, Submodule.span_le]
    rintro _ ⟨b, rfl⟩
    exact hD b
  /- ### Local rings of schemes over `k` -/
  have cbf_isScalarTower_of_eq {X Y : Scheme.{u}} (sX : X ⟶ Spec (.of k))
      (sY : Y ⟶ Spec (.of k)) {x : X} {y : Y} (φ : Y.presheaf.stalk y ⟶ X.presheaf.stalk x)
      (hφ : ((Scheme.ΓSpecIso (.of k)).inv ≫ sY.appTop ≫
          Y.presheaf.germ ⊤ y (TopologicalSpace.Opens.mem_top _)) ≫ φ =
        (Scheme.ΓSpecIso (.of k)).inv ≫ sX.appTop ≫
          X.presheaf.germ ⊤ x (TopologicalSpace.Opens.mem_top _)) :
      letI := stalkAlgebra sY y
      letI := stalkAlgebra sX x
      letI := φ.hom.toAlgebra
      IsScalarTower k (Y.presheaf.stalk y) (X.presheaf.stalk x) := by
    letI := stalkAlgebra sY y
    letI := stalkAlgebra sX x
    letI := φ.hom.toAlgebra
    exact IsScalarTower.of_algebraMap_eq' (congrArg CommRingCat.Hom.hom hφ).symm
  have cbf_hφ_stalkMap {X Y : Scheme.{u}} (sY : Y ⟶ Spec (.of k)) (f : X ⟶ Y) (x : X) :
      ((Scheme.ΓSpecIso (.of k)).inv ≫ sY.appTop ≫
          Y.presheaf.germ ⊤ (f x) (TopologicalSpace.Opens.mem_top _)) ≫ f.stalkMap x =
        (Scheme.ΓSpecIso (.of k)).inv ≫ (f ≫ sY).appTop ≫
          X.presheaf.germ ⊤ x (TopologicalSpace.Opens.mem_top _) := by
    simp only [Category.assoc, Scheme.Hom.germ_stalkMap, Scheme.Hom.comp_appTop]
    rfl
  have cbf_hφ_stalkSpecializes {X : Scheme.{u}} (sX : X ⟶ Spec (.of k)) {x x' : X}
      (h : x' ⤳ x) :
      ((Scheme.ΓSpecIso (.of k)).inv ≫ sX.appTop ≫
          X.presheaf.germ ⊤ x (TopologicalSpace.Opens.mem_top _)) ≫
        X.presheaf.stalkSpecializes h =
        (Scheme.ΓSpecIso (.of k)).inv ≫ sX.appTop ≫
          X.presheaf.germ ⊤ x' (TopologicalSpace.Opens.mem_top _) := by
    simp only [Category.assoc, TopCat.Presheaf.germ_stalkSpecializes]
  have cbf_hφ_eqToHom {X : Scheme.{u}} (sX : X ⟶ Spec (.of k)) {x x' : X} (h : x = x') :
      ((Scheme.ΓSpecIso (.of k)).inv ≫ sX.appTop ≫
          X.presheaf.germ ⊤ x (TopologicalSpace.Opens.mem_top _)) ≫
        eqToHom (congrArg X.presheaf.stalk h) =
        (Scheme.ΓSpecIso (.of k)).inv ≫ sX.appTop ≫
          X.presheaf.germ ⊤ x' (TopologicalSpace.Opens.mem_top _) := by
    subst h
    simp
  have cbf_essFiniteType_stalk {X : Scheme.{u}} (sX : X ⟶ Spec (.of k))
      [LocallyOfFiniteType sX] (x : X) :
      letI := stalkAlgebra sX x
      Algebra.EssFiniteType k (X.presheaf.stalk x) := by
    let := stalkAlgebra sX x
    obtain ⟨_, ⟨U, hU, rfl⟩, hxU, -⟩ :=
      X.isBasis_affineOpens.exists_subset_of_mem_open (Set.mem_univ x) isOpen_univ
    have hU' : IsAffineOpen U := hU
    let x' : U := ⟨x, hxU⟩
    let := sectionAlgebra sX U
    have := finiteType_sectionAlgebra sX hU'
    let : Algebra Γ(X, U) (X.presheaf.stalk x) :=
      TopCat.Presheaf.algebra_section_stalk X.presheaf x'
    have := isScalarTower_section_stalk sX U x'
    have := hU'.isLocalization_stalk x'
    have : Algebra.EssFiniteType Γ(X, U) (X.presheaf.stalk x) :=
      .of_isLocalization _ (hU'.primeIdealOf x').asIdeal.primeCompl
    exact .comp k Γ(X, U) (X.presheaf.stalk x)
  have cbf_formallySmooth_stalk {X : Scheme.{u}} (sX : X ⟶ Spec (.of k))
      [LocallyOfFiniteType sX] (hX : IsSmoothScheme sX) (x : X) :
      letI := stalkAlgebra sX x
      Algebra.FormallySmooth k (X.presheaf.stalk x) := by
    have : LocallyOfFinitePresentation sX :=
      LocallyOfFinitePresentation.iff_locallyOfFiniteType.mpr inferInstance
    have hx : x ∈ sX.smoothLocus := by
      rw [← smoothLocus_eq_smoothLocus, hX]
      trivial
    rw [Scheme.Hom.mem_smoothLocus] at hx
    let g : CommRingCat.of k ⟶ (Spec (.of k)).presheaf.stalk (sX x) :=
      (Scheme.ΓSpecIso (.of k)).inv ≫
        (Spec (.of k)).presheaf.germ ⊤ _ (TopologicalSpace.Opens.mem_top _)
    have hiso : IsIso g := by
      rw [ConcreteCategory.isIso_iff_bijective]
      exact ⟨RingHom.injective _, MMP.Positivity.surjective_algebraMap_stalk_Spec _⟩
    have hcomp : g ≫ sX.stalkMap x =
        (Scheme.ΓSpecIso (.of k)).inv ≫ sX.appTop ≫
          X.presheaf.germ ⊤ x (TopologicalSpace.Opens.mem_top _) := by
      erw [Category.assoc, Scheme.Hom.germ_stalkMap sX ⊤ x (TopologicalSpace.Opens.mem_top _)]
      rfl
    rw [← RingHom.FormallySmooth.respectsIso.cancel_left_isIso g, ← CommRingCat.hom_comp,
      hcomp] at hx
    exact hx
  have cbf_formallySmooth_stalkMap {X Y : Scheme.{u}} (f : X ⟶ Y) [Smooth f] (x : X) :
      letI := (f.stalkMap x).hom.toAlgebra
      Algebra.FormallySmooth (Y.presheaf.stalk (f x)) (X.presheaf.stalk x) := by
    have hmem : x ∈ f.smoothLocus := by rw [f.smoothLocus_eq_top]; trivial
    exact Scheme.Hom.mem_smoothLocus.mp hmem
  have cbf_finrank_eq_trdeg_of_formallySmooth (k K : Type u) [Field k]
      [Field K] [Algebra k K] [Algebra.EssFiniteType k K] [Algebra.FormallySmooth k K] :
      Module.finrank K Ω[K⁄k] = (Algebra.trdeg k K).toNat := by
    have h := (trdeg_eq_finrank_kaehlerDifferential_sub_finrank_h1Cotangent k K).2.2
    rw [Module.finrank_zero_of_subsingleton (M := Algebra.H1Cotangent k K), Nat.cast_zero,
      sub_zero] at h
    exact_mod_cast h.symm
  have cbf_toNat_trdeg_le_finrank (k K : Type u) [Field k] [Field K] [Algebra k K]
      [Algebra.EssFiniteType k K] :
      (Algebra.trdeg k K).toNat ≤ Module.finrank K Ω[K⁄k] := by
    have h := (trdeg_eq_finrank_kaehlerDifferential_sub_finrank_h1Cotangent k K).2.2
    omega
  -- On a smooth integral scheme of dimension `N` over `k`, `Ω_{𝒪_{X,z}/k}` is free of rank `N`.
  have cbf_basis_stalk {X : Scheme.{u}} (sX : X ⟶ Spec (.of k)) [IsIntegral X]
      [LocallyOfFiniteType sX] (hX : IsSmoothScheme sX) {N : ℕ}
      (hN : topologicalKrullDim X = N) (z : X) :
      letI := stalkAlgebra sX z
      Nonempty (Module.Basis (Fin N) (X.presheaf.stalk z) Ω[X.presheaf.stalk z⁄k]) := by
    let := stalkAlgebra sX z
    let := functionFieldAlgebra sX
    have := isScalarTower_stalk_functionField sX z
    have := cbf_formallySmooth_stalk sX hX z
    have := cbf_essFiniteType_stalk sX z
    have : Module.Free (X.presheaf.stalk z) Ω[X.presheaf.stalk z⁄k] :=
      Module.free_of_flat_of_isLocalRing
    have := essFiniteType_functionField (sX := sX)
    have : Algebra.FormallySmooth (X.presheaf.stalk z) X.functionField :=
      Algebra.FormallySmooth.of_isLocalization (nonZeroDivisors _)
    have : Algebra.FormallySmooth k X.functionField :=
      Algebra.FormallySmooth.comp k (X.presheaf.stalk z) X.functionField
    have h := (finrank_kaehlerDifferential_eq_of_isFractionRing (k := k)
      (A := X.presheaf.stalk z) (K := X.functionField)).symm.trans
      ((cbf_finrank_eq_trdeg_of_formallySmooth k X.functionField).trans
        (toNat_trdeg_functionField_of_topologicalKrullDim_eq hN))
    exact ⟨Module.finBasisOfFinrankEq _ _ h⟩
  -- The order of a form against a spanning family at a specialization: if `v` is a family of
  -- `d ≤ dim Ω_{k(X)/k}` differentials spanning `Ω_{𝒪_{X,z}/k}` and `τ = c · (v₁ ∧ ⋯ ∧ v_d)`,
  -- then `ord_Γ(τ) = v_Γ(c)` for every prime divisor `Γ` through `z`.
  have cbf_ordForm_eq {X : Scheme.{u}} {sX : X ⟶ Spec (.of k)} [IsIntegral X]
      [IsLocallyNoetherian X] {z : X} {d : ℕ}
      {v : letI := stalkAlgebra sX z; Fin d → Ω[X.presheaf.stalk z⁄k]}
      (hv : letI := stalkAlgebra sX z; Submodule.span (X.presheaf.stalk z) (Set.range v) = ⊤)
      (hd : letI := functionFieldAlgebra sX;
        d ≤ Module.finrank X.functionField Ω[X.functionField⁄k])
      {τ : RationalPluriForms sX d 1} {c : X.functionField}
      (hc : letI := stalkAlgebra sX z; letI := functionFieldAlgebra sX;
        haveI := isScalarTower_stalk_functionField sX z;
        cbfE1 X.functionField d τ =
          c • topFormsMap k (X.presheaf.stalk z) X.functionField d (exteriorPower.ιMulti _ d v))
      (Γ : PrimeDivisor X) (hΓ : Γ.genericPoint ⤳ z) :
      Γ.ordForm τ = X.ord c Γ.genericPoint := by
    let := stalkAlgebra sX z
    let := functionFieldAlgebra sX
    have := isScalarTower_stalk_functionField sX z
    let := stalkAlgebra sX Γ.genericPoint
    have := isScalarTower_stalk_functionField sX Γ.genericPoint
    let : Algebra (X.presheaf.stalk z) Γ.localRing :=
      (X.presheaf.stalkSpecializes hΓ).hom.toAlgebra
    have : IsScalarTower k (X.presheaf.stalk z) Γ.localRing :=
      cbf_isScalarTower_of_eq sX sX _ (cbf_hφ_stalkSpecializes sX hΓ)
    have : IsScalarTower (X.presheaf.stalk z) Γ.localRing X.functionField :=
      IsScalarTower.of_algebraMap_eq fun r => (algebraMap_stalkSpecializes hΓ r).symm
    have hloc := MMP.Intersection.isLocalization_stalkSpecializes hΓ
    have hw : Submodule.span Γ.localRing (Set.range fun i =>
        KaehlerDifferential.map k k (X.presheaf.stalk z) Γ.localRing (v i)) = ⊤ := by
      have := span_eq_top_of_isLocalizedModule Γ.localRing
        ((IsLocalRing.maximalIdeal Γ.localRing).comap
          (X.presheaf.stalkSpecializes hΓ).hom).primeCompl
        (KaehlerDifferential.map k k (X.presheaf.stalk z) Γ.localRing) hv
      rw [← Set.range_comp] at this
      exact this
    obtain ⟨hσ, h0⟩ := cbf_gen_of_span (K := X.functionField) hw hd
    have hσ' : topFormsMap k Γ.localRing X.functionField d (exteriorPower.ιMulti _ d fun i =>
        KaehlerDifferential.map k k (X.presheaf.stalk z) Γ.localRing (v i)) =
        topFormsMap k (X.presheaf.stalk z) X.functionField d (exteriorPower.ιMulti _ d v) := by
      simp only [topFormsMap_ιMulti, cbf_kaehler_map_map]
    unfold PrimeDivisor.ordForm
    exact cbf_ordAt_eq Γ.ord_mul_of_ne_zero (fun _ ha => Γ.ord_algebraMap_of_isUnit ha) hσ h0
      (hc.trans (by rw [hσ']))
  /- ### Rational functions and orders -/
  have cbf_germ_eq_rationalFunctionsEquivFunctionField_symm {X : Scheme.{u}} [IsIntegral X]
      (U : X.Opens) (s : Γ(X, U)) (h : genericPoint X ∈ U) (Z : irreducibleComponents X)
      (hZ : componentGenericPoint X Z ∈ U) :
      (rationalFunctionsEquivFunctionField X).symm (X.presheaf.germ U (genericPoint X) h s) Z =
        X.presheaf.germ U (componentGenericPoint X Z) hZ s := by
    haveI : Finite (irreducibleComponents X) := by
      rw [irreducibleComponents_eq_singleton]
      infer_instance
    let D : Stacks.Chow.DenseOpen X := ⟨U, U.isOpen.dense ⟨_, h⟩⟩
    have key : (rationalFunctionsEquivFunctionField X).symm
        (X.presheaf.germ U (genericPoint X) h s) =
        (Stacks.Chow.rationalFunctionsEquivStalks X).1 (Stacks.Chow.ofSection X D s) := by
      rw [RingEquiv.symm_apply_eq, ← (Stacks.Chow.rationalFunctionsEquivFunctionField X).2 D s h]
      change _ = (Stacks.Chow.rationalFunctionsEquivFunctionField X).1
        ((Stacks.Chow.rationalFunctionsEquivStalks X).1.symm _)
      rw [RingEquiv.symm_apply_apply]
    rw [key]
    exact (Stacks.Chow.rationalFunctionsEquivStalks X).2 D s Z hZ
  have cbf_componentGenericPoint_eq {X : Scheme.{u}} [IsIntegral X]
      (Z : irreducibleComponents X) : componentGenericPoint X Z = genericPoint X := by
    have hZ : Z.1 = Set.univ := by
      simpa [irreducibleComponents_eq_singleton] using Z.2
    have h1 := isGenericPoint_componentGenericPoint X Z
    rw [hZ] at h1
    exact h1.eq (genericPoint_spec X)
  have cbf_stalkSpecializes_rationalFunctionsEquivFunctionField_symm {X : Scheme.{u}}
      [IsIntegral X] (Z : irreducibleComponents X) (φ : X.functionField) :
      (X.presheaf.stalkSpecializes ((genericPoint_spec X).specializes
          (Set.mem_univ (componentGenericPoint X Z)))).hom
        ((rationalFunctionsEquivFunctionField X).symm φ Z) = φ := by
    obtain ⟨U, hx, s, rfl⟩ := X.presheaf.germ_exist (x := genericPoint X) φ
    have hZ : componentGenericPoint X Z ∈ U := (cbf_componentGenericPoint_eq Z) ▸ hx
    rw [cbf_germ_eq_rationalFunctionsEquivFunctionField_symm U s hx Z hZ,
      TopCat.Presheaf.germ_stalkSpecializes_apply]
  have cbf_valuation_rationalFunctionsEquivFunctionField_symm {X : Scheme.{u}} [IsIntegral X]
      [IsLocallyNoetherian X] [IsNormal X] (E : MMP.Mori.PrimeDivisor X) (φ : X.functionField) :
      E.valuation ((rationalFunctionsEquivFunctionField X).symm φ E.component) =
        X.ordHom E.genericPoint E.coheight_genericPoint φ := by
    set a := (rationalFunctionsEquivFunctionField X).symm φ E.component
    let ψ := (X.presheaf.stalkSpecializes ((genericPoint_spec X).specializes
          (Set.mem_univ (componentGenericPoint X E.component)))).hom
    have hψ : ψ a = φ := cbf_stalkSpecializes_rationalFunctionsEquivFunctionField_symm _ φ
    letI := E.toComponent.hom.toAlgebra
    haveI := isFractionRing_stalkToRationalFunctions E.genericPoint_mem_component
    haveI : Ring.KrullDimLE 1 E.localRing := krullDimLE_of_coheight_le E.coheight_genericPoint.le
    let alg1 := IsLocalization.algEquiv (nonZeroDivisors E.localRing)
      (X.presheaf.stalk (componentGenericPoint X E.component)) (FractionRing E.localRing)
    let Eq := (IsLocalization.algEquiv (nonZeroDivisors E.localRing) (FractionRing E.localRing)
      X.functionField).toRingEquiv
    have hEq : ∀ r : E.localRing, Eq (algebraMap E.localRing (FractionRing E.localRing) r) =
        algebraMap E.localRing X.functionField (RingEquiv.refl E.localRing r) := fun r =>
      (IsLocalization.algEquiv (nonZeroDivisors E.localRing) (FractionRing E.localRing)
        X.functionField).commutes r
    have hcomp : Eq (alg1 a) = φ := by
      rw [← hψ]
      have : (Eq.toRingHom.comp alg1.toRingEquiv.toRingHom) = ψ := by
        refine IsLocalization.ringHom_ext (nonZeroDivisors E.localRing) ?_
        ext r
        simp only [RingHom.comp_apply]
        change Eq (alg1 (algebraMap _ _ r)) = _
        rw [AlgEquiv.commutes, hEq]
        change _ = ψ ((X.presheaf.stalkSpecializes E.specializes_genericPoint).hom r)
        simp only [ψ]
        rw [← CommRingCat.comp_apply, TopCat.Presheaf.stalkSpecializes_comp]
        rfl
      exact congrArg (fun f => f a) this
    change Ring.ordFrac E.localRing (alg1 a) = Ring.ordFrac E.localRing φ
    rw [← hcomp]
    exact (Stacks.Chow.ordFrac_congr (RingEquiv.refl E.localRing) Eq hEq (alg1 a)).symm
  -- The valuation along `F` of a nonzero element `c` of the stalk at the generic point is the
  -- order along `F` of the rational function `c` represents.
  have cbf_valuation_eq_exp_ord {X : Scheme.{u}} [IsIntegral X] [IsLocallyNoetherian X]
      [IsNormal X] (F : MMP.Mori.PrimeDivisor X)
      (c : X.presheaf.stalk (componentGenericPoint X F.component)) (χ : X.functionField)
      (hc : (X.presheaf.stalkSpecializes ((genericPoint_spec X).specializes
        (Set.mem_univ (componentGenericPoint X F.component)))).hom c = χ) (hχ : χ ≠ 0) :
      F.valuation c = WithZero.exp (X.ord χ F.genericPoint) := by
    letI := (RationalFunctions.isField_stalk X F.component).toField
    have hcχ : c = (rationalFunctionsEquivFunctionField X).symm χ F.component :=
      RingHom.injective (X.presheaf.stalkSpecializes ((genericPoint_spec X).specializes
        (Set.mem_univ (componentGenericPoint X F.component)))).hom
        (hc.trans (cbf_stalkSpecializes_rationalFunctionsEquivFunctionField_symm _ χ).symm)
    rw [hcχ, cbf_valuation_rationalFunctionsEquivFunctionField_symm,
      (Scheme.ord_eq_iff F.coheight_genericPoint hχ).mp rfl]
    rfl
  -- The order of a unit of `K(Y)` along a prime divisor is that of the rational function.
  have cbf_ord_eq_ord_rationalFunctionsEquivFunctionField {Y : Scheme.{u}} [IsIntegral Y]
      [IsLocallyNoetherian Y] [IsNormal Y] (P : MMP.Mori.PrimeDivisor Y)
      (ψ : (RationalFunctions Y)ˣ) :
      P.ord ψ = Y.ord (rationalFunctionsEquivFunctionField Y ψ) P.genericPoint := by
    have hψ : rationalFunctionsEquivFunctionField Y ψ ≠ 0 :=
      (ψ.isUnit.map (rationalFunctionsEquivFunctionField Y)).ne_zero
    have h := cbf_valuation_eq_exp_ord P ((ψ : RationalFunctions Y) P.component) _ (by
      have := cbf_stalkSpecializes_rationalFunctionsEquivFunctionField_symm P.component
        (rationalFunctionsEquivFunctionField Y ψ)
      rwa [RingEquiv.symm_apply_apply] at this) hψ
    rw [P.valuation_component] at h
    exact WithZero.exp_injective h
  -- The coefficient along `F` of the pull-back of a Cartier divisor with local equation `ψ`
  -- near `φ(η_F)` is the order of `φ^*ψ` along `F`.
  have cbf_coeff_eq_ord_of_isPullback {X Y : Scheme.{u}} [IsIntegral X]
      [IsLocallyNoetherian X] [IsNormal X] [IsIntegral Y] [IsLocallyNoetherian Y] [IsNormal Y]
      (φ : X ⟶ Y) [IsDominant φ] {B : Divisor Y}
      {hB : ∀ Z : irreducibleComponents X, φ (componentGenericPoint X Z) ∉ B.supp}
      {B' : Divisor X} (h : B.IsPullback φ hB B') {U : Y.Opens} {ψ : (RationalFunctions Y)ˣ}
      (hψ : B.IsLocalEquation U ψ) (F : MMP.Mori.PrimeDivisor X) (hF : φ F.genericPoint ∈ U) :
      B'.coeff F =
        X.ord (functionFieldMap φ (rationalFunctionsEquivFunctionField Y ψ)) F.genericPoint := by
    have hFU : (F.support ∩ φ ⁻¹ᵁ U).Nonempty := (F.genericPoint_mem_iff (φ ⁻¹ᵁ U)).mp hF
    rw [h U ψ hψ F hFU]
    obtain ⟨W, hW⟩ := exists_mem_irreducibleComponents (φ (componentGenericPoint X F.component))
    have hmem := F.map_componentGenericPoint_mem φ hFU
    obtain ⟨a, ha⟩ := hψ.exists_unit_stalk hmem (hB _) hW
    rw [pullbackComponent_eq hB hψ hmem hW a ha]
    set χ := functionFieldMap φ (rationalFunctionsEquivFunctionField Y ψ)
    have hχ : χ ≠ 0 := (map_ne_zero_iff _ (functionFieldMap φ).injective).mpr
      (ψ.isUnit.map (rationalFunctionsEquivFunctionField Y)).ne_zero
    have h1 := F.valuation_eq_exp_ordUnit
      (Units.map (φ.stalkMap (componentGenericPoint X F.component)).hom.toMonoidHom a)
    rw [cbf_valuation_eq_exp_ord F _ χ ?_ hχ] at h1
    · exact (WithZero.exp_injective h1).symm
    change algebraMap (X.presheaf.stalk (componentGenericPoint X F.component)) X.functionField
      ((φ.stalkMap _).hom a) = χ
    rw [← functionFieldMap_algebraMap_stalk, ← algebraMap_stalkSpecializes
      ((isGenericPoint_componentGenericPoint Y W).specializes hW)]
    change functionFieldMap φ ((Y.presheaf.stalkSpecializes _).hom
      ((stalkToRationalFunctions Y hW).hom a)) = χ
    rw [ha]
    have := cbf_stalkSpecializes_rationalFunctionsEquivFunctionField_symm W
      (rationalFunctionsEquivFunctionField Y ψ)
    rw [RingEquiv.symm_apply_apply] at this
    rw [this]
  -- A nonzero rational function whose order equals the coefficient of `D` along every prime
  -- divisor through `x` is (the image of) a local equation of `D` near `x`.
  have cbf_exists_isLocalEquation {X : Scheme.{u}} [IsIntegral X] [IsLocallyNoetherian X]
      [IsNormal X] [CompactSpace X] (D : Divisor X) (x : X) {g : X.functionField} (hg : g ≠ 0)
      (h : ∀ Γ : PrimeDivisor X, Γ.genericPoint ⤳ x → D.coeff Γ = X.ord g Γ.genericPoint) :
      ∃ ψ : (RationalFunctions X)ˣ, rationalFunctionsEquivFunctionField X ψ = g ∧
        ∃ U : X.Opens, x ∈ U ∧ D.IsLocalEquation U ψ := by
    classical
    let ψ : (RationalFunctions X)ˣ :=
      Units.map (rationalFunctionsEquivFunctionField X).symm.toMonoidHom (Units.mk0 g hg)
    have hψ : rationalFunctionsEquivFunctionField X ψ = g := by simp [ψ]
    have hord : ∀ Γ : PrimeDivisor X, Γ.ord ψ = X.ord g Γ.genericPoint := fun Γ => by
      rw [cbf_ord_eq_ord_rationalFunctionsEquivFunctionField, hψ]
    refine ⟨ψ, hψ, ?_⟩
    set bad : Set (PrimeDivisor X) := {Γ | D.coeff Γ ≠ Γ.ord ψ}
    have hfin : bad.Finite := by
      refine ((D.support.finite_toSet).union (finite_ord_ne_zero ψ)).subset ?_
      intro Γ hΓ
      by_cases h0 : D.coeff Γ = 0
      · right
        intro h1
        exact hΓ (by rw [h0]; exact h1.symm)
      · left
        exact Finsupp.mem_support_iff.mpr h0
    have hclosed : IsClosed (⋃ Γ ∈ bad, Γ.support) :=
      hfin.isClosed_biUnion fun Γ _ => by
        rw [AlgebraicGeometry.PrimeDivisor.support_eq_closure]
        exact isClosed_closure
    refine ⟨⟨(⋃ Γ ∈ bad, Γ.support)ᶜ, hclosed.isOpen_compl⟩, ?_, ?_⟩
    · intro hx
      obtain ⟨Γ, hΓ, hxΓ⟩ := Set.mem_iUnion₂.mp hx
      rw [AlgebraicGeometry.PrimeDivisor.support_eq_closure] at hxΓ
      exact hΓ (by rw [h Γ (specializes_iff_mem_closure.mpr hxΓ), hord])
    · rintro E ⟨y, hyE, hyU⟩
      by_contra hne
      exact hyU (Set.mem_iUnion₂.mpr ⟨E, hne, hyE⟩)
  have cbf_algebraMap_eqToHom {X : Scheme.{u}} [IsIntegral X] {y₁ y₂ : X} (h : y₁ = y₂)
      (r : X.presheaf.stalk y₁) :
      algebraMap (X.presheaf.stalk y₂) X.functionField
        ((eqToHom (congrArg X.presheaf.stalk h)).hom r) =
        algebraMap (X.presheaf.stalk y₁) X.functionField r := by
    subst h
    simp
  have cbf_exists_smul_eq {K L : Type u} [Semiring K] [AddCommMonoid L] [Module K L]
      {w : L} (hw : Submodule.span K {w} = ⊤) (x : L) : ∃ c : K, x = c • w := by
    obtain ⟨c, hc⟩ := Submodule.mem_span_singleton.mp
      (hw ▸ Submodule.mem_top : x ∈ Submodule.span K {w})
    exact ⟨c, hc.symm⟩
  /- ### Local rings in a base-change square -/
  have cbf_stalkCongr_of_eq {X : TopCat.{u}} (F : X.Presheaf CommRingCat.{u})
      {x y : X} (h : x = y) :
      (F.stalkCongr (.of_eq h)).hom = eqToHom (congrArg F.stalk h) := by
    subst y
    simp [TopCat.Presheaf.stalkCongr]
  have cbf_pullbackMap_of_comp_mono_isIso {A B W Z : Scheme.{u}}
      (a : A ⟶ W) (b : B ⟶ W) (i : W ⟶ Z) [Mono i] :
      IsIso (pullback.map a b (a ≫ i) (b ≫ i) (𝟙 A) (𝟙 B) i
        (by simp) (by simp)) := by
    let kk : pullback (a ≫ i) (b ≫ i) ⟶ pullback a b :=
      pullback.lift (pullback.fst _ _) (pullback.snd _ _)
        ((cancel_mono i).mp (by simpa only [Category.assoc] using
          (pullback.condition : pullback.fst (a ≫ i) (b ≫ i) ≫ (a ≫ i) =
            pullback.snd (a ≫ i) (b ≫ i) ≫ (b ≫ i))))
    refine ⟨⟨kk, ?_, ?_⟩⟩ <;> ext <;> simp [kk, pullback.map, Category.assoc]
  have cbf_specMap_eqToHom_stalkMap_fromSpecStalk {X Y : Scheme.{u}} (g : X ⟶ Y) (x : X)
      {z : Y} (h : z = g.base x) :
      Spec.map (eqToHom (congrArg Y.presheaf.stalk h) ≫ g.stalkMap x) ≫
        Y.fromSpecStalk z = X.fromSpecStalk x ≫ g := by
    cases h
    simp
  have cbf_flat_isPreimmersion_pullbackMap_of_comp_mono
      {A B W X Y Z : Scheme.{u}} (a : A ⟶ W) (b : B ⟶ W)
      (i : W ⟶ Z) [Mono i] (u : A ⟶ X) (v : B ⟶ Y)
      (f : X ⟶ Z) (g : Y ⟶ Z)
      (e₁ : a ≫ i = u ≫ f) (e₂ : b ≫ i = v ≫ g)
      [Flat u] [Flat v] [IsPreimmersion u] [IsPreimmersion v] :
      Flat (pullback.map a b f g u v i e₁ e₂) ∧
        IsPreimmersion (pullback.map a b f g u v i e₁ e₂) := by
    let m₀ : pullback a b ⟶ pullback (a ≫ i) (b ≫ i) :=
      pullback.map a b (a ≫ i) (b ≫ i) (𝟙 A) (𝟙 B) i (by simp) (by simp)
    let m₁ : pullback (a ≫ i) (b ≫ i) ⟶ pullback f g :=
      pullback.map (a ≫ i) (b ≫ i) f g u v (𝟙 Z)
        (by simpa using e₁) (by simpa using e₂)
    have : IsIso m₀ := cbf_pullbackMap_of_comp_mono_isIso a b i
    have : Flat m₁ :=
      MorphismProperty.pullbackMap (P := @Flat) (h₁ := inferInstance)
        (h₂ := inferInstance) e₁ e₂
    let : MorphismProperty.IsStableUnderComposition (@IsPreimmersion) :=
      ⟨fun _ _ h₁ h₂ => by
        let := h₁
        let := h₂
        infer_instance⟩
    have : IsPreimmersion m₁ :=
      MorphismProperty.pullbackMap (P := @IsPreimmersion) (h₁ := inferInstance)
        (h₂ := inferInstance) e₁ e₂
    have hw : pullback.map a b f g u v i e₁ e₂ = m₀ ≫ m₁ := by
      ext <;> simp [m₀, m₁, pullback.map, Category.assoc]
    rw [hw]
    exact ⟨inferInstance, inferInstance⟩
  -- The local ring at a point of a scheme-theoretic fibre product is a localization of the
  -- tensor product of the local rings at its two images over the local ring of the base.
  have cbf_pullback_stalk_isLocalization
      {X Y Y' : Scheme.{u}} (f : X ⟶ Y) (g : Y' ⟶ Y)
      (x' : (pullback f g).carrier) :
      let pX : pullback f g ⟶ X := pullback.fst f g
      let pY : pullback f g ⟶ Y' := pullback.snd f g
      let h : (pX ≫ f).base x' = (pY ≫ g).base x' :=
        congrArg (fun k : pullback f g ⟶ Y => k.base x') pullback.condition
      let R := Y.presheaf.stalk ((pX ≫ f).base x')
      let A := X.presheaf.stalk (pX.base x')
      let B := Y'.presheaf.stalk (pY.base x')
      let C := (pullback f g).presheaf.stalk x'
      letI : Algebra R A := (f.stalkMap (pX.base x')).hom.toAlgebra
      letI : Algebra R B :=
        ((eqToHom (congrArg Y.presheaf.stalk h)) ≫ g.stalkMap (pY.base x')).hom.toAlgebra
      ∃ φ : TensorProduct R A B →+* C,
        φ.comp Algebra.TensorProduct.includeLeftRingHom = (pX.stalkMap x').hom ∧
        φ.comp Algebra.TensorProduct.includeRight.toRingHom = (pY.stalkMap x').hom ∧
        letI : Algebra (TensorProduct R A B) C := φ.toAlgebra
        ∃ M : Submonoid (TensorProduct R A B), IsLocalization M C := by
    dsimp only
    let : Algebra (Y.presheaf.stalk ((pullback.fst f g ≫ f).base x'))
        (X.presheaf.stalk ((pullback.fst f g).base x')) :=
      (f.stalkMap ((pullback.fst f g).base x')).hom.toAlgebra
    let : Algebra (Y.presheaf.stalk ((pullback.fst f g ≫ f).base x'))
        (Y'.presheaf.stalk ((pullback.snd f g).base x')) :=
      ((eqToHom (congrArg Y.presheaf.stalk
          (congrArg (fun k : pullback f g ⟶ Y => k.base x')
            pullback.condition))) ≫
        g.stalkMap ((pullback.snd f g).base x')).hom.toAlgebra
    let : Algebra _ _ := ((pullback.fst f g ≫ f).stalkMap x').hom.toAlgebra
    let a : X.presheaf.stalk ((pullback.fst f g).base x') →ₐ[
        Y.presheaf.stalk ((pullback.fst f g ≫ f).base x')]
        (pullback f g).presheaf.stalk x' :=
      AlgHom.mk' ((pullback.fst f g).stalkMap x').hom (by
      intro r z
      change ((pullback.fst f g).stalkMap x').hom
          ((f.stalkMap _).hom r * z) =
        (((pullback.fst f g ≫ f).stalkMap x').hom r) *
          ((pullback.fst f g).stalkMap x').hom z
      rw [map_mul]
      congr 1
      exact DFunLike.congr_fun
        (congrArg CommRingCat.Hom.hom
          (Scheme.Hom.stalkMap_comp (pullback.fst f g) f x')) r |>.symm)
    let b : Y'.presheaf.stalk ((pullback.snd f g).base x') →ₐ[
        Y.presheaf.stalk ((pullback.fst f g ≫ f).base x')]
        (pullback f g).presheaf.stalk x' :=
      AlgHom.mk' ((pullback.snd f g).stalkMap x').hom (by
      intro r z
      change ((pullback.snd f g).stalkMap x').hom
          ((((eqToHom _) ≫ g.stalkMap _).hom r) * z) =
        (((pullback.fst f g ≫ f).stalkMap x').hom r) *
          ((pullback.snd f g).stalkMap x').hom z
      rw [map_mul]
      congr 1
      change (((eqToHom _) ≫ g.stalkMap _ ≫
        (pullback.snd f g).stalkMap x').hom r) =
          ((pullback.fst f g ≫ f).stalkMap x').hom r
      have e := (Scheme.Hom.stalkMap_congr_hom
        (pullback.fst f g ≫ f) (pullback.snd f g ≫ g)
          pullback.condition x').symm
      rw [cbf_stalkCongr_of_eq Y.presheaf (congrArg (fun k : pullback f g ⟶ Y => k.base x')
        pullback.condition), Scheme.Hom.stalkMap_comp] at e
      exact DFunLike.congr_fun (CommRingCat.hom_ext_iff.mp e) r)
    let φ : TensorProduct _ _ _ →+* _ :=
      (Algebra.TensorProduct.lift a b fun _ _ => .all _ _).toRingHom
    have hleft : φ.comp Algebra.TensorProduct.includeLeftRingHom =
        ((pullback.fst f g).stalkMap x').hom :=
      congrArg AlgHom.toRingHom
        (Algebra.TensorProduct.lift_comp_includeLeft a b fun _ _ => .all _ _)
    have hright : φ.comp Algebra.TensorProduct.includeRight.toRingHom =
        ((pullback.snd f g).stalkMap x').hom :=
      congrArg AlgHom.toRingHom
        (Algebra.TensorProduct.lift_comp_includeRight a b fun _ _ => .all _ _)
    refine ⟨φ, hleft, hright, ?_⟩
    let x := (pullback.fst f g).base x'
    let y := (pullback.snd f g).base x'
    let z := (pullback.fst f g ≫ f).base x'
    let R := Y.presheaf.stalk z
    let A := X.presheaf.stalk x
    let B := Y'.presheaf.stalk y
    let T := TensorProduct R A B
    let α : Spec (.of A) ⟶ Spec (.of R) :=
      Spec.map (CommRingCat.ofHom (algebraMap R A))
    let β : Spec (.of B) ⟶ Spec (.of R) :=
      Spec.map (CommRingCat.ofHom (algebraMap R B))
    let u : Spec (.of A) ⟶ X := X.fromSpecStalk x
    let v : Spec (.of B) ⟶ Y' := Y'.fromSpecStalk y
    let i : Spec (.of R) ⟶ Y := Y.fromSpecStalk z
    have e₁ : α ≫ i = u ≫ f := by
      change Spec.map (f.stalkMap x) ≫ Y.fromSpecStalk (f.base x) =
        X.fromSpecStalk x ≫ f
      exact Scheme.SpecMap_stalkMap_fromSpecStalk f
    have e₂ : β ≫ i = v ≫ g := by
      change Spec.map (eqToHom (congrArg Y.presheaf.stalk
        (congrArg (fun k : pullback f g ⟶ Y => k.base x')
          pullback.condition)) ≫ g.stalkMap y) ≫
          Y.fromSpecStalk z = Y'.fromSpecStalk y ≫ g
      exact cbf_specMap_eqToHom_stalkMap_fromSpecStalk g y
        (congrArg (fun k : pullback f g ⟶ Y => k.base x')
          pullback.condition)
    let wQ : pullback α β ⟶ pullback f g :=
      pullback.map α β f g u v i e₁ e₂
    let w : Spec (.of T) ⟶ pullback f g :=
      (pullbackSpecIso R A B).inv ≫ wQ
    have : Flat u := flat_fromSpecStalk X x
    have : Flat v := flat_fromSpecStalk Y' y
    have : IsPreimmersion u := inferInstance
    have : IsPreimmersion v := inferInstance
    have hwQ := cbf_flat_isPreimmersion_pullbackMap_of_comp_mono
      α β i u v f g e₁ e₂
    have : Flat wQ := hwQ.1
    have : IsPreimmersion wQ := hwQ.2
    have : Flat w := inferInstance
    have : IsPreimmersion w := inferInstance
    have hwLeft : w ≫ pullback.fst f g =
        Spec.map (CommRingCat.ofHom
          (Algebra.TensorProduct.includeLeftRingHom : A →+* T)) ≫ u := by
      simp only [w, wQ, Category.assoc, pullback.lift_fst, pullback.map]
      rw [pullbackSpecIso_inv_fst_assoc]
    have hwRight : w ≫ pullback.snd f g =
        Spec.map (CommRingCat.ofHom
          (Algebra.TensorProduct.includeRight.toRingHom : B →+* T)) ≫ v := by
      simp only [w, wQ, Category.assoc, pullback.lift_snd, pullback.map]
      rw [pullbackSpecIso_inv_snd_assoc]
      rfl
    let φC : CommRingCat.of T ⟶ (pullback f g).presheaf.stalk x' :=
      CommRingCat.ofHom φ
    have heL : CommRingCat.ofHom
        (Algebra.TensorProduct.includeLeftRingHom : A →+* T) ≫ φC =
          (pullback.fst f g).stalkMap x' :=
      CommRingCat.hom_ext hleft
    have heR : CommRingCat.ofHom
        (Algebra.TensorProduct.includeRight.toRingHom : B →+* T) ≫ φC =
          (pullback.snd f g).stalkMap x' :=
      CommRingCat.hom_ext hright
    have hfac : Spec.map φC ≫ w = (pullback f g).fromSpecStalk x' := by
      apply pullback.hom_ext
      · rw [Category.assoc, hwLeft, ← Category.assoc, ← Spec.map_comp, heL]
        exact Scheme.SpecMap_stalkMap_fromSpecStalk (pullback.fst f g)
      · rw [Category.assoc, hwRight, ← Category.assoc, ← Spec.map_comp, heR]
        exact Scheme.SpecMap_stalkMap_fromSpecStalk (pullback.snd f g)
    let C := (pullback f g).presheaf.stalk x'
    let q : Spec (.of T) := Spec.map φC (IsLocalRing.closedPoint C)
    have : IsIso (w.stalkMap q) := isIso_stalkMap_of_flat_isPreimmersion w q
    let ρ : (Spec (.of T)).presheaf.stalk q ⟶ CommRingCat.of C :=
      Scheme.stalkClosedPointTo (Spec.map φC)
    have hρcomp : IsIso (w.stalkMap q ≫ ρ) := by
      have h : IsIso (Scheme.stalkClosedPointTo (Spec.map φC ≫ w)) := by
        rw [hfac, Scheme.stalkClosedPointTo_fromSpecStalk]
        infer_instance
      change IsIso (w.stalkMap ((Spec.map φC) (IsLocalRing.closedPoint C)) ≫
        Scheme.stalkClosedPointTo (Spec.map φC))
      rw [← Scheme.stalkClosedPointTo_comp]
      exact h
    have : IsIso ρ := (isIso_comp_left_iff _ _).mp hρcomp
    let : Algebra T ((Spec (.of T)).presheaf.stalk q) :=
      StructureSheaf.stalkAlgebra T q
    have hmap : CommRingCat.ofHom
        (algebraMap T ((Spec (.of T)).presheaf.stalk q)) ≫ ρ = φC := by
      change StructureSheaf.toStalk T q ≫ ρ = φC
      rw [show StructureSheaf.toStalk T q =
        (Scheme.ΓSpecIso (.of T)).inv ≫
          (Spec (.of T)).presheaf.germ ⊤ q trivial from rfl]
      dsimp only [ρ, q]
      calc
        _ = (Scheme.ΓSpecIso (CommRingCat.of T)).inv ≫
            ((Spec (CommRingCat.of T)).presheaf.germ ⊤ q trivial ≫ ρ) :=
          Category.assoc _ _ _
        _ = (Scheme.ΓSpecIso (CommRingCat.of T)).inv ≫
            ((Scheme.ΓSpecIso (CommRingCat.of T)).hom ≫ φC) := by
          rw [Scheme.germ_stalkClosedPointTo_Spec]
        _ = φC := by simp
    let e : ((Spec (.of T)).presheaf.stalk q : Type _) ≃+* C :=
      (asIso ρ).commRingCatIsoToRingEquiv
    have he (r : T) : e (algebraMap T ((Spec (.of T)).presheaf.stalk q) r) =
        φ r :=
      DFunLike.congr_fun (CommRingCat.hom_ext_iff.mp hmap) r
    let : Algebra T C := φ.toAlgebra
    let ae : ((Spec (.of T)).presheaf.stalk q : Type _) ≃ₐ[T] C :=
      AlgEquiv.ofRingEquiv he
    let pp : PrimeSpectrum T := q
    have : IsLocalization.AtPrime
        ((Spec (.of T)).presheaf.stalk q) pp.asIdeal := by
      change IsLocalization.AtPrime
        ((Spec (.of T)).presheaf.stalk pp) pp.asIdeal
      exact StructureSheaf.IsLocalization.to_stalk (CommRingCat.of T) pp
    exact ⟨pp.asIdeal.primeCompl,
      IsLocalization.isLocalization_of_algEquiv pp.asIdeal.primeCompl ae⟩
  /- ### The proof proper -/
  haveI : IsDominant (pullback.fst p α) := isDominant_pullbackFst_of_isOpenMap p α
    (@Scheme.Hom.isOpenMap _ _ p (UniversallyOpen.of_flat p))
  haveI : IsDominant (pullback.snd p α) :=
    ⟨(@Scheme.Hom.isOpenMap _ _ (pullback.snd p α)
      (UniversallyOpen.of_flat _)).isOpen_range.dense (Set.range_nonempty _)⟩
  -- the function fields and their dimensions
  let := functionFieldAlgebra sT
  let := functionFieldAlgebra (p ≫ sT)
  let := functionFieldAlgebra (α ≫ sT)
  let := functionFieldAlgebra (pullback.fst p α ≫ p ≫ sT)
  let := functionFieldMapAlgebra α
  have := isScalarTower_functionFieldMap sT α
  let := functionFieldMapAlgebra (pullback.fst p α)
  have := isScalarTower_functionFieldMap (p ≫ sT) (pullback.fst p α)
  have := essFiniteType_functionField (sX := sT)
  have := essFiniteType_functionField (sX := p ≫ sT)
  have := essFiniteType_functionField (sX := α ≫ sT)
  have := essFiniteType_functionField (sX := pullback.fst p α ≫ p ≫ sT)
  have hdT := toNat_trdeg_functionField_of_topologicalKrullDim_eq (sX := sT) hl
  have hdT' := toNat_trdeg_functionField_of_topologicalKrullDim_eq (sX := α ≫ sT) hl'
  have hdV := toNat_trdeg_functionField_of_topologicalKrullDim_eq (sX := p ≫ sT) hn
  have hlT : l ≤ Module.finrank T.functionField Ω[T.functionField⁄k] :=
    hdT ▸ cbf_toNat_trdeg_le_finrank k T.functionField
  have hlT' : l ≤ Module.finrank T'.functionField Ω[T'.functionField⁄k] :=
    hdT' ▸ cbf_toNat_trdeg_le_finrank k T'.functionField
  have hnV : n ≤ Module.finrank V.functionField Ω[V.functionField⁄k] :=
    hdV ▸ cbf_toNat_trdeg_le_finrank k V.functionField
  have hnV' : n ≤ Module.finrank (pullback p α).functionField
      Ω[(pullback p α).functionField⁄k] := by
    refine le_trans ?_ (cbf_toNat_trdeg_le_finrank k (pullback p α).functionField)
    rw [← hdV]
    exact Cardinal.toNat_le_toNat (trdeg_le_of_injective
      (IsScalarTower.toAlgHom k V.functionField (pullback p α).functionField)
      (RingHom.injective _)) (trdeg_lt_aleph0 _ _)
  refine Finsupp.ext fun E' => ?_
  change (divisorOfForm _).coeff E' = DivisorWithCoeffs.coeff (_ + _) E'
  -- the four local rings at the generic point of `E'`
  have hyy : (pullback.fst p α ≫ p).base E'.genericPoint =
      (pullback.snd p α ≫ α).base E'.genericPoint :=
    congrArg (fun f : pullback p α ⟶ T => f.base E'.genericPoint) pullback.condition
  obtain ⟨φ, hφa, hφb, M, hM⟩ :=
    cbf_pullback_stalk_isLocalization p α E'.genericPoint
  let iR := stalkAlgebra sT ((pullback.fst p α ≫ p).base E'.genericPoint)
  let iA := stalkAlgebra (p ≫ sT) ((pullback.fst p α).base E'.genericPoint)
  let iR' := stalkAlgebra (α ≫ sT) ((pullback.snd p α).base E'.genericPoint)
  let iB := stalkAlgebra (pullback.fst p α ≫ p ≫ sT) E'.genericPoint
  let RA : Algebra (T.presheaf.stalk ((pullback.fst p α ≫ p).base E'.genericPoint))
      (V.presheaf.stalk ((pullback.fst p α).base E'.genericPoint)) :=
    (p.stalkMap ((pullback.fst p α).base E'.genericPoint)).hom.toAlgebra
  let RR' : Algebra (T.presheaf.stalk ((pullback.fst p α ≫ p).base E'.genericPoint))
      (T'.presheaf.stalk ((pullback.snd p α).base E'.genericPoint)) :=
    (eqToHom (congrArg T.presheaf.stalk hyy) ≫
      α.stalkMap ((pullback.snd p α).base E'.genericPoint)).hom.toAlgebra
  let AB : Algebra (V.presheaf.stalk ((pullback.fst p α).base E'.genericPoint))
      ((pullback p α).presheaf.stalk E'.genericPoint) :=
    ((pullback.fst p α).stalkMap E'.genericPoint).hom.toAlgebra
  let R'B : Algebra (T'.presheaf.stalk ((pullback.snd p α).base E'.genericPoint))
      ((pullback p α).presheaf.stalk E'.genericPoint) :=
    ((pullback.snd p α).stalkMap E'.genericPoint).hom.toAlgebra
  let RB : Algebra (T.presheaf.stalk ((pullback.fst p α ≫ p).base E'.genericPoint))
      ((pullback p α).presheaf.stalk E'.genericPoint) :=
    ((pullback.fst p α ≫ p).stalkMap E'.genericPoint).hom.toAlgebra
  have tRA : IsScalarTower k (T.presheaf.stalk ((pullback.fst p α ≫ p).base E'.genericPoint))
      (V.presheaf.stalk ((pullback.fst p α).base E'.genericPoint)) :=
    cbf_isScalarTower_of_eq (p ≫ sT) sT _ (cbf_hφ_stalkMap sT p _)
  have tRR' : IsScalarTower k (T.presheaf.stalk ((pullback.fst p α ≫ p).base E'.genericPoint))
      (T'.presheaf.stalk ((pullback.snd p α).base E'.genericPoint)) :=
    cbf_isScalarTower_of_eq (α ≫ sT) sT _ (by
      have h1 := cbf_hφ_eqToHom sT hyy
      have h2 := cbf_hφ_stalkMap sT α ((pullback.snd p α).base E'.genericPoint)
      exact (Category.assoc _ _ _).symm.trans ((congrArg (fun g => g ≫
        α.stalkMap ((pullback.snd p α).base E'.genericPoint)) h1).trans h2))
  have tAB : IsScalarTower k (V.presheaf.stalk ((pullback.fst p α).base E'.genericPoint))
      ((pullback p α).presheaf.stalk E'.genericPoint) :=
    cbf_isScalarTower_of_eq (pullback.fst p α ≫ p ≫ sT) (p ≫ sT) _
      (cbf_hφ_stalkMap (p ≫ sT) (pullback.fst p α) _)
  have tR'B : IsScalarTower k (T'.presheaf.stalk ((pullback.snd p α).base E'.genericPoint))
      ((pullback p α).presheaf.stalk E'.genericPoint) :=
    cbf_isScalarTower_of_eq (pullback.fst p α ≫ p ≫ sT) (α ≫ sT) _
      ((cbf_hφ_stalkMap (α ≫ sT) (pullback.snd p α) _).trans (by rw [pullback.condition_assoc]))
  have tRB : IsScalarTower k (T.presheaf.stalk ((pullback.fst p α ≫ p).base E'.genericPoint))
      ((pullback p α).presheaf.stalk E'.genericPoint) :=
    cbf_isScalarTower_of_eq (pullback.fst p α ≫ p ≫ sT) sT _
      ((cbf_hφ_stalkMap sT (pullback.fst p α ≫ p) _).trans (by rw [Category.assoc]))
  have tRAB : IsScalarTower (T.presheaf.stalk ((pullback.fst p α ≫ p).base E'.genericPoint))
      (V.presheaf.stalk ((pullback.fst p α).base E'.genericPoint))
      ((pullback p α).presheaf.stalk E'.genericPoint) :=
    IsScalarTower.of_algebraMap_eq'
      (congrArg CommRingCat.Hom.hom (Scheme.Hom.stalkMap_comp (pullback.fst p α) p _))
  have tRR'B : IsScalarTower (T.presheaf.stalk ((pullback.fst p α ≫ p).base E'.genericPoint))
      (T'.presheaf.stalk ((pullback.snd p α).base E'.genericPoint))
      ((pullback p α).presheaf.stalk E'.genericPoint) := by
    refine IsScalarTower.of_algebraMap_eq fun r => ?_
    change ((pullback.fst p α ≫ p).stalkMap E'.genericPoint).hom r =
      ((pullback.snd p α).stalkMap E'.genericPoint).hom
        ((eqToHom (congrArg T.presheaf.stalk hyy) ≫
          α.stalkMap ((pullback.snd p α).base E'.genericPoint)).hom r)
    rw [show ((pullback.fst p α ≫ p).stalkMap E'.genericPoint).hom r =
        ((pullback.fst p α).stalkMap E'.genericPoint).hom
          ((p.stalkMap ((pullback.fst p α).base E'.genericPoint)).hom r) by
        rw [Scheme.Hom.stalkMap_comp]; rfl, ← hφa, ← hφb, RingHom.comp_apply, RingHom.comp_apply]
    change φ (algebraMap _ _ r ⊗ₜ[_] 1) = φ (1 ⊗ₜ[_] algebraMap _ _ r)
    rw [Algebra.algebraMap_eq_smul_one, Algebra.algebraMap_eq_smul_one, TensorProduct.smul_tmul]
  -- the maps to the function fields
  have tkA : IsScalarTower k (V.presheaf.stalk ((pullback.fst p α).base E'.genericPoint))
      V.functionField :=
    isScalarTower_stalk_functionField (p ≫ sT) _
  have tkB : IsScalarTower k ((pullback p α).presheaf.stalk E'.genericPoint)
      (pullback p α).functionField :=
    isScalarTower_stalk_functionField (pullback.fst p α ≫ p ≫ sT) _
  have tkR : IsScalarTower k (T.presheaf.stalk ((pullback.fst p α ≫ p).base E'.genericPoint))
      T.functionField := isScalarTower_stalk_functionField sT _
  have tkR' : IsScalarTower k (T'.presheaf.stalk ((pullback.snd p α).base E'.genericPoint))
      T'.functionField :=
    isScalarTower_stalk_functionField (α ≫ sT) _
  let AKV' : Algebra (V.presheaf.stalk ((pullback.fst p α).base E'.genericPoint))
      (pullback p α).functionField :=
    ((algebraMap V.functionField (pullback p α).functionField).comp
      (algebraMap (V.presheaf.stalk ((pullback.fst p α).base E'.genericPoint))
        V.functionField)).toAlgebra
  have tA1 : IsScalarTower (V.presheaf.stalk ((pullback.fst p α).base E'.genericPoint))
      V.functionField (pullback p α).functionField := IsScalarTower.of_algebraMap_eq' rfl
  have tA2 : IsScalarTower (V.presheaf.stalk ((pullback.fst p α).base E'.genericPoint))
      ((pullback p α).presheaf.stalk E'.genericPoint) (pullback p α).functionField :=
    IsScalarTower.of_algebraMap_eq fun a =>
      functionFieldMap_algebraMap_stalk (pullback.fst p α) E'.genericPoint a
  have tA0 : IsScalarTower k (V.presheaf.stalk ((pullback.fst p α).base E'.genericPoint))
      (pullback p α).functionField := IsScalarTower.of_algebraMap_eq fun r => by
    rw [IsScalarTower.algebraMap_apply k V.functionField (pullback p α).functionField,
      IsScalarTower.algebraMap_apply k (V.presheaf.stalk ((pullback.fst p α).base
        E'.genericPoint)) V.functionField]
    rfl
  let RKT' : Algebra (T.presheaf.stalk ((pullback.fst p α ≫ p).base E'.genericPoint))
      T'.functionField :=
    ((algebraMap T.functionField T'.functionField).comp
      (algebraMap (T.presheaf.stalk ((pullback.fst p α ≫ p).base E'.genericPoint))
        T.functionField)).toAlgebra
  have tT1 : IsScalarTower (T.presheaf.stalk ((pullback.fst p α ≫ p).base E'.genericPoint))
      T.functionField T'.functionField := IsScalarTower.of_algebraMap_eq' rfl
  have tT2 : IsScalarTower (T.presheaf.stalk ((pullback.fst p α ≫ p).base E'.genericPoint))
      (T'.presheaf.stalk ((pullback.snd p α).base E'.genericPoint)) T'.functionField :=
    IsScalarTower.of_algebraMap_eq fun r => by
      change functionFieldMap α (algebraMap _ T.functionField r) =
        algebraMap _ T'.functionField ((α.stalkMap _).hom
          ((eqToHom (congrArg T.presheaf.stalk hyy)).hom r))
      have e := functionFieldMap_algebraMap_stalk α ((pullback.snd p α).base E'.genericPoint)
        ((eqToHom (congrArg T.presheaf.stalk hyy)).hom r)
      exact (congrArg (functionFieldMap α) (cbf_algebraMap_eqToHom hyy r)).symm.trans e
  have tT0 : IsScalarTower k (T.presheaf.stalk ((pullback.fst p α ≫ p).base E'.genericPoint))
      T'.functionField := IsScalarTower.of_algebraMap_eq fun r => by
    rw [IsScalarTower.algebraMap_apply k T.functionField T'.functionField,
      IsScalarTower.algebraMap_apply k (T.presheaf.stalk ((pullback.fst p α ≫ p).base
        E'.genericPoint)) T.functionField]
    rfl
  -- bases of differentials
  obtain ⟨bω⟩ := cbf_basis_stalk sT hT hl ((pullback.fst p α ≫ p).base E'.genericPoint)
  obtain ⟨bθ⟩ := cbf_basis_stalk (α ≫ sT) hT' hl' ((pullback.snd p α).base E'.genericPoint)
  obtain ⟨bA⟩ := cbf_basis_stalk (p ≫ sT) hV hn ((pullback.fst p α).base E'.genericPoint)
  have : Algebra.FormallySmooth
      (T.presheaf.stalk ((pullback.fst p α ≫ p).base E'.genericPoint))
      (V.presheaf.stalk ((pullback.fst p α).base E'.genericPoint)) :=
    cbf_formallySmooth_stalkMap p _
  have : Algebra.EssFiniteType k (V.presheaf.stalk ((pullback.fst p α).base E'.genericPoint)) :=
    cbf_essFiniteType_stalk (p ≫ sT) _
  have : Algebra.EssFiniteType (T.presheaf.stalk ((pullback.fst p α ≫ p).base E'.genericPoint))
      (V.presheaf.stalk ((pullback.fst p α).base E'.genericPoint)) :=
    Algebra.EssFiniteType.of_comp k _ _
  obtain ⟨d, ζ, hli, hspA⟩ := cbf_exists_append_basis
    (A := V.presheaf.stalk ((pullback.fst p α).base E'.genericPoint)) bω
  have hdl : d + l = n := by
    have h1 := Module.finrank_eq_card_basis (Module.Basis.mk hli hspA.ge)
    have h2 := Module.finrank_eq_card_basis bA
    have h3 : Fintype.card (Fin (d + l)) = Fintype.card (Fin n) := h1.symm.trans h2
    simpa using h3
  subst hdl
  -- the forms
  obtain ⟨hσA, h0A⟩ := cbf_gen_of_span (K := V.functionField) hspA hnV
  obtain ⟨a, ha⟩ := cbf_exists_smul_eq (span_singleton_topFormsMap
    (nonZeroDivisors (V.presheaf.stalk ((pullback.fst p α).base E'.genericPoint))) hσA)
    (cbfE1 V.functionField (d + l) Ω)
  obtain ⟨hτR, h0R⟩ := cbf_gen_of_span (K := T.functionField) bω.span_eq hlT
  obtain ⟨b, hb⟩ := cbf_exists_smul_eq (span_singleton_topFormsMap
    (nonZeroDivisors (T.presheaf.stalk ((pullback.fst p α ≫ p).base E'.genericPoint))) hτR)
    (cbfE1 T.functionField l ω)
  obtain ⟨hθ, h0θ⟩ := cbf_gen_of_span (K := T'.functionField) bθ.span_eq hlT'
  obtain ⟨c, hc⟩ := cbf_exists_smul_eq hθ (topFormsMap k _
    (T'.presheaf.stalk ((pullback.snd p α).base E'.genericPoint)) l
    (exteriorPower.ιMulti _ l bω))
  have hc' : exteriorPower.ιMulti (T'.presheaf.stalk ((pullback.snd p α).base E'.genericPoint)) l
      (fun j => KaehlerDifferential.map k k
        (T.presheaf.stalk ((pullback.fst p α ≫ p).base E'.genericPoint))
        (T'.presheaf.stalk ((pullback.snd p α).base E'.genericPoint)) (bω j)) =
      c • exteriorPower.ιMulti (T'.presheaf.stalk ((pullback.snd p α).base E'.genericPoint)) l
        bθ := by
    rw [topFormsMap_ιMulti] at hc
    exact hc
  -- the pull-back along `α`
  have hαw : topFormsMap k T.functionField T'.functionField l
      (topFormsMap k (T.presheaf.stalk ((pullback.fst p α ≫ p).base E'.genericPoint))
        T.functionField l (exteriorPower.ιMulti _ l bω)) =
      algebraMap (T'.presheaf.stalk ((pullback.snd p α).base E'.genericPoint))
          T'.functionField c •
        topFormsMap k (T'.presheaf.stalk ((pullback.snd p α).base E'.genericPoint))
          T'.functionField l (exteriorPower.ιMulti _ l bθ) := by
    rw [cbf_topFormsMap_topFormsMap
        (A := (T.presheaf.stalk ((pullback.fst p α ≫ p).base E'.genericPoint)))
        (A' := T.functionField) (K := T'.functionField),
      ← cbf_topFormsMap_topFormsMap
        (A := (T.presheaf.stalk ((pullback.fst p α ≫ p).base E'.genericPoint)))
        (A' := (T'.presheaf.stalk ((pullback.snd p α).base E'.genericPoint)))
        (K := T'.functionField), hc,
      LinearMap.map_smul, algebraMap_smul]
  have hc0 : algebraMap (T'.presheaf.stalk ((pullback.snd p α).base E'.genericPoint))
      T'.functionField c ≠ 0 := by
    intro h0
    obtain ⟨ω₀, hω₀⟩ := cbf_exists_pullbackGenerator (K' := T'.functionField) hαω
    obtain ⟨e, he⟩ := cbf_exists_smul_eq (span_singleton_topFormsMap
      (nonZeroDivisors (T.presheaf.stalk ((pullback.fst p α ≫ p).base E'.genericPoint))) hτR) ω₀
    apply hω₀.2.2
    rw [he, LinearMap.map_smul, hαw, h0, zero_smul, smul_zero]
  have hgenα : IsPullbackGenerator T'.functionField
      (topFormsMap k (T.presheaf.stalk ((pullback.fst p α ≫ p).base E'.genericPoint))
        T.functionField l (exteriorPower.ιMulti _ l bω)) :=
    ⟨span_singleton_topFormsMap
      (nonZeroDivisors (T.presheaf.stalk ((pullback.fst p α ≫ p).base E'.genericPoint))) hτR, by
      rw [hαw, Submodule.span_singleton_smul_eq (IsUnit.mk0 _ hc0)]
      exact span_singleton_topFormsMap
        (nonZeroDivisors (T'.presheaf.stalk ((pullback.snd p α).base E'.genericPoint))) hθ, by
      rw [hαw]
      exact smul_ne_zero hc0 h0θ⟩
  have hαω' : cbfE1 T'.functionField l (pullbackRationalPluriForms sT α ω) =
      (algebraMap T.functionField T'.functionField b *
          algebraMap (T'.presheaf.stalk ((pullback.snd p α).base E'.genericPoint))
            T'.functionField c) •
        topFormsMap k (T'.presheaf.stalk ((pullback.snd p α).base E'.genericPoint))
          T'.functionField l (exteriorPower.ιMulti _ l bθ) := by
    refine (cbfE1_pullbackForms (K' := T'.functionField) hgenα ω).trans ?_
    rw [hb, LinearMap.map_smul, hαw,
      ← algebraMap_smul T'.functionField b, smul_smul]
  -- the pull-back along `pr`
  have hspB := cbf_span_baseChange φ hφa hφb M hM ζ bω bθ hspA bθ.span_eq
  obtain ⟨hσB, h0B⟩ := cbf_gen_of_span (K := (pullback p α).functionField) hspB hnV'
  have hAB : topFormsMap k (V.presheaf.stalk ((pullback.fst p α).base E'.genericPoint))
      ((pullback p α).presheaf.stalk E'.genericPoint) (d + l)
      (exteriorPower.ιMulti _ (d + l)
        (Fin.append ζ fun j => KaehlerDifferential.map k k
          (T.presheaf.stalk ((pullback.fst p α ≫ p).base E'.genericPoint))
          (V.presheaf.stalk ((pullback.fst p α).base E'.genericPoint)) (bω j))) =
      algebraMap (T'.presheaf.stalk ((pullback.snd p α).base E'.genericPoint))
          ((pullback p α).presheaf.stalk E'.genericPoint) c •
        exteriorPower.ιMulti ((pullback p α).presheaf.stalk E'.genericPoint) (d + l)
          (Fin.append (fun i => KaehlerDifferential.map k k
              (V.presheaf.stalk ((pullback.fst p α).base E'.genericPoint))
              ((pullback p α).presheaf.stalk E'.genericPoint) (ζ i))
            (fun j => KaehlerDifferential.map k k
              (T'.presheaf.stalk ((pullback.snd p α).base E'.genericPoint))
              ((pullback p α).presheaf.stalk E'.genericPoint) (bθ j))) := by
    rw [topFormsMap_ιMulti]
    rw [show (fun i => KaehlerDifferential.map k k
          (V.presheaf.stalk ((pullback.fst p α).base E'.genericPoint))
          ((pullback p α).presheaf.stalk E'.genericPoint)
          (Fin.append ζ (fun j => KaehlerDifferential.map k k
            (T.presheaf.stalk ((pullback.fst p α ≫ p).base E'.genericPoint))
            (V.presheaf.stalk ((pullback.fst p α).base E'.genericPoint)) (bω j)) i)) =
        Fin.append (fun i => KaehlerDifferential.map k k
            (V.presheaf.stalk ((pullback.fst p α).base E'.genericPoint))
            ((pullback p α).presheaf.stalk E'.genericPoint) (ζ i))
          (⇑(KaehlerDifferential.map k k
              (T'.presheaf.stalk ((pullback.snd p α).base E'.genericPoint))
              ((pullback p α).presheaf.stalk E'.genericPoint)) ∘
            fun j => KaehlerDifferential.map k k
              (T.presheaf.stalk ((pullback.fst p α ≫ p).base E'.genericPoint))
              (T'.presheaf.stalk ((pullback.snd p α).base E'.genericPoint)) (bω j)) from ?_]
    · exact cbf_ιMulti_append_eq_smul
        (S := (T'.presheaf.stalk ((pullback.snd p α).base E'.genericPoint)))
        (S' := ((pullback p α).presheaf.stalk E'.genericPoint)) _
        (KaehlerDifferential.map k k
          (T'.presheaf.stalk ((pullback.snd p α).base E'.genericPoint))
          ((pullback p α).presheaf.stalk E'.genericPoint)) hc'
    · funext i
      refine Fin.addCases (fun i => ?_) (fun j => ?_) i
      · simp only [Fin.append_left]
      · simp only [Fin.append_right, Function.comp_apply, cbf_kaehler_map_map]
  have hprw : topFormsMap k V.functionField (pullback p α).functionField (d + l)
      (topFormsMap k (V.presheaf.stalk ((pullback.fst p α).base E'.genericPoint))
        V.functionField (d + l) (exteriorPower.ιMulti _ (d + l)
          (Fin.append ζ fun j => KaehlerDifferential.map k k
            (T.presheaf.stalk ((pullback.fst p α ≫ p).base E'.genericPoint))
            (V.presheaf.stalk ((pullback.fst p α).base E'.genericPoint)) (bω j)))) =
      algebraMap ((pullback p α).presheaf.stalk E'.genericPoint) (pullback p α).functionField
          (algebraMap (T'.presheaf.stalk ((pullback.snd p α).base E'.genericPoint))
            ((pullback p α).presheaf.stalk E'.genericPoint) c) •
        topFormsMap k ((pullback p α).presheaf.stalk E'.genericPoint)
          (pullback p α).functionField (d + l)
          (exteriorPower.ιMulti ((pullback p α).presheaf.stalk E'.genericPoint) (d + l)
            (Fin.append (fun i => KaehlerDifferential.map k k
                (V.presheaf.stalk ((pullback.fst p α).base E'.genericPoint))
                ((pullback p α).presheaf.stalk E'.genericPoint) (ζ i))
              (fun j => KaehlerDifferential.map k k
                (T'.presheaf.stalk ((pullback.snd p α).base E'.genericPoint))
                ((pullback p α).presheaf.stalk E'.genericPoint) (bθ j)))) := by
    rw [cbf_topFormsMap_topFormsMap
        (A := (V.presheaf.stalk ((pullback.fst p α).base E'.genericPoint)))
        (A' := V.functionField) (K := (pullback p α).functionField),
      ← cbf_topFormsMap_topFormsMap
        (A := (V.presheaf.stalk ((pullback.fst p α).base E'.genericPoint)))
        (A' := ((pullback p α).presheaf.stalk E'.genericPoint))
        (K := (pullback p α).functionField),
      hAB, LinearMap.map_smul, algebraMap_smul (pullback p α).functionField
        (algebraMap (T'.presheaf.stalk ((pullback.snd p α).base E'.genericPoint))
          ((pullback p α).presheaf.stalk E'.genericPoint) c)]
  have hcV : algebraMap ((pullback p α).presheaf.stalk E'.genericPoint)
        (pullback p α).functionField
        (algebraMap (T'.presheaf.stalk ((pullback.snd p α).base E'.genericPoint))
          ((pullback p α).presheaf.stalk E'.genericPoint) c) =
      functionFieldMap (pullback.snd p α)
        (algebraMap (T'.presheaf.stalk ((pullback.snd p α).base E'.genericPoint))
          T'.functionField c) :=
    (functionFieldMap_algebraMap_stalk (pullback.snd p α) E'.genericPoint c).symm
  have hcV0 : algebraMap ((pullback p α).presheaf.stalk E'.genericPoint)
        (pullback p α).functionField
        (algebraMap (T'.presheaf.stalk ((pullback.snd p α).base E'.genericPoint))
          ((pullback p α).presheaf.stalk E'.genericPoint) c) ≠ 0 := by
    rw [hcV]
    exact (map_ne_zero_iff _ (functionFieldMap (pullback.snd p α)).injective).mpr hc0
  have hgenpr : IsPullbackGenerator (pullback p α).functionField
      (topFormsMap k (V.presheaf.stalk ((pullback.fst p α).base E'.genericPoint))
        V.functionField (d + l) (exteriorPower.ιMulti _ (d + l)
          (Fin.append ζ fun j => KaehlerDifferential.map k k
            (T.presheaf.stalk ((pullback.fst p α ≫ p).base E'.genericPoint))
            (V.presheaf.stalk ((pullback.fst p α).base E'.genericPoint)) (bω j)))) :=
    ⟨span_singleton_topFormsMap
      (nonZeroDivisors (V.presheaf.stalk ((pullback.fst p α).base E'.genericPoint))) hσA, by
      rw [hprw, Submodule.span_singleton_smul_eq (IsUnit.mk0 _ hcV0)]
      exact span_singleton_topFormsMap
        (nonZeroDivisors ((pullback p α).presheaf.stalk E'.genericPoint)) hσB, by
      rw [hprw]
      exact smul_ne_zero hcV0 h0B⟩
  have hprΩ : cbfE1 (pullback p α).functionField (d + l)
      (pullbackRationalPluriForms (p ≫ sT) (pullback.fst p α) Ω) =
      (algebraMap V.functionField (pullback p α).functionField a *
        algebraMap ((pullback p α).presheaf.stalk E'.genericPoint) (pullback p α).functionField
          (algebraMap (T'.presheaf.stalk ((pullback.snd p α).base E'.genericPoint))
            ((pullback p α).presheaf.stalk E'.genericPoint) c)) •
        topFormsMap k ((pullback p α).presheaf.stalk E'.genericPoint)
          (pullback p α).functionField (d + l)
          (exteriorPower.ιMulti ((pullback p α).presheaf.stalk E'.genericPoint) (d + l)
            (Fin.append (fun i => KaehlerDifferential.map k k
                (V.presheaf.stalk ((pullback.fst p α).base E'.genericPoint))
                ((pullback p α).presheaf.stalk E'.genericPoint) (ζ i))
              (fun j => KaehlerDifferential.map k k
                (T'.presheaf.stalk ((pullback.snd p α).base E'.genericPoint))
                ((pullback p α).presheaf.stalk E'.genericPoint) (bθ j)))) := by
    refine (cbfE1_pullbackForms (K' := (pullback p α).functionField) hgenpr Ω).trans ?_
    rw [ha, LinearMap.map_smul, hprw,
      ← algebraMap_smul (pullback p α).functionField a, smul_smul]
  -- comparing coefficients
  have ha0 : a ≠ 0 := by
    rintro rfl
    apply hΩ
    rw [zero_smul] at ha
    exact (cbfE1 V.functionField (d + l)).map_eq_zero_iff.mp ha
  have hb0 : b ≠ 0 := by
    rintro rfl
    apply hαω
    rw [map_zero, zero_mul, zero_smul] at hαω'
    exact (cbfE1 T'.functionField l).map_eq_zero_iff.mp hαω'
  obtain ⟨ψA, hψA, UA, hxUA, hUA⟩ := cbf_exists_isLocalEquation (divisorOfForm Ω)
    ((pullback.fst p α).base E'.genericPoint) ha0 fun Γ hΓ => by
      rw [coeff_divisorOfForm]
      exact cbf_ordForm_eq (sX := p ≫ sT) hspA hnV ha Γ hΓ
  obtain ⟨ψT, hψT, UT, hyUT, hUT⟩ := cbf_exists_isLocalEquation (divisorOfForm ω)
    ((pullback.fst p α ≫ p).base E'.genericPoint) hb0 fun Γ hΓ => by
      rw [coeff_divisorOfForm]
      exact cbf_ordForm_eq (sX := sT) bω.span_eq hlT hb Γ hΓ
  have hαb0 : algebraMap T.functionField T'.functionField b ≠ 0 := (map_ne_zero _).mpr hb0
  obtain ⟨ψG, hψG, UG, hyUG, hUG⟩ := cbf_exists_isLocalEquation
    (divisorOfForm (pullbackRationalPluriForms sT α ω) -
      (divisorOfForm ω).pullback (Threefold.Resolution.isCartier_of_isSmoothScheme hT _)
        (Flips.map_componentGenericPoint_notMem_supp_of_isDominant α _))
    ((pullback.snd p α).base E'.genericPoint) hc0 fun Γ hΓ => by
      have hΓU : α.base Γ.genericPoint ∈ UT :=
        (α.base.hom.map_specializes hΓ).mem_open UT.isOpen (hyy ▸ hyUT)
      rw [DivisorWithCoeffs.coeff_sub, coeff_divisorOfForm,
        cbf_ordForm_eq (sX := α ≫ sT) bθ.span_eq hlT' hαω' Γ hΓ,
        cbf_coeff_eq_ord_of_isPullback α (Divisor.isPullback_pullback _ _) hUT Γ hΓU,
        hψT, Scheme.ord_mul hαb0 hc0]
      change T'.ord (algebraMap T.functionField T'.functionField b) Γ.genericPoint + _ -
        T'.ord (algebraMap T.functionField T'.functionField b) Γ.genericPoint = _
      ring
  have hpa0 : algebraMap V.functionField (pullback p α).functionField a ≠ 0 :=
    (map_ne_zero _).mpr ha0
  have hpc0 : functionFieldMap (pullback.snd p α)
      (algebraMap (T'.presheaf.stalk ((pullback.snd p α).base E'.genericPoint))
        T'.functionField c) ≠ 0 := by
    rw [← hcV]
    exact hcV0
  rw [DivisorWithCoeffs.coeff_add, coeff_divisorOfForm,
    cbf_ordForm_eq (sX := pullback.fst p α ≫ p ≫ sT) hspB hnV' hprΩ E' specializes_rfl,
    cbf_coeff_eq_ord_of_isPullback (pullback.fst p α) (Divisor.isPullback_pullback _ _) hUA E'
      hxUA,
    cbf_coeff_eq_ord_of_isPullback (pullback.snd p α) (Divisor.isPullback_pullback _ _) hUG E'
      hyUG,
    hψA, hψG, hcV, Scheme.ord_mul hpa0 hpc0]
  rfl

end MMP.Mori

end
