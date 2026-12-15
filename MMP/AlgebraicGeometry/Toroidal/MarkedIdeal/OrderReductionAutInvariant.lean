module
public import Mathlib
public import MMP.Attr
public import MMP.AlgebraicGeometry.Toroidal.OrderReduction.Functor.Defs
public import MMP.AlgebraicGeometry.Toroidal.CobordantBlowup.Defs
public import MMP.AlgebraicGeometry.Toroidal.CobordantBlowup.Centre.ReesAlgebra
public import MMP.AlgebraicGeometry.Toroidal.CobordantBlowup.Centre.WeightedSectionIdeal
public import MMP.AlgebraicGeometry.Toroidal.CobordantBlowup.Centre.WeightedSectionIdealSmoothPullback
public import MMP.AlgebraicGeometry.Toroidal.OrderReduction.ContactIndependence.StageSections
public import MMP.AlgebraicGeometry.Toroidal.OrderReduction.Descent.EqualThrough

/-!
# Order reductions are invariant under automorphisms

Let `𝓕` be an order reduction functor on `𝒞_n` (`IsLogOrderReductionFunctor`), let
`(W, ℐ, a) ∈ 𝒞_n` with `𝓕(W, ℐ, a) = σ = (W_i, T_i, K_i^{1/d_i}, λ_i)` a labelled cobordant
sequence, and let `γ` be an automorphism of `W` over `B` with `γ⁻¹(D_W) = D_W` and `γ^*ℐ = ℐ`. The
automorphism `γ` is a test morphism, and the compatibility of `𝓕` with test morphisms gives
`σ = 𝓕(W, γ^*ℐ, a) = γ^*σ`. Comparing `σ` and `γ^*σ` stage by stage gives automorphisms `γ_i` of
the stages `W_i`: `γ_0 = γ`, every ideal of sections `J^{(i)}_e` of the `i`-th centre
(`weightedSectionIdeal`) is `γ_i`-stable, and `γ_{i+1}` is the automorphism of the cobordant
blow-up `W_{i+1} ⊆ Spec_{W_i} A(J^{(i)})` (`IsCobordantBlowup`, `weightedReesAlgebra`) given by
`f s^{-e} ↦ γ_i^*(f) s^{-e}`. Each `γ_i` preserves `D_{W_i}`, lies over `γ_{i-1}` along the
blow-up, and commutes with the action of `T_i`; and `γ ↦ γ_i` is compatible with composition and
identities, so that a group acting on `W` by automorphisms over `B` preserving `D_W` and `ℐ` acts
on every `W_i`.

## Main results

* `IsLogOrderReductionFunctor.exists_monoidHom_aut_of_eq_some`: for a group `G` acting on `W` by
  automorphisms over `B` preserving `D_W` and `ℐ`, the action lifts, stage by stage, to actions of
  `G` on all stages `W_i` of `𝓕(W, ℐ, a)` preserving `D_{W_i}`, the ideals `J^{(i)}_e` and the
  exceptional coordinates, lying over the action on `W_{i-1}` and commuting with the action of
  `T_i`.

## Implementation notes

* The functoriality of `γ ↦ γ_i` is expressed through group actions: for every group `G` and
  every homomorphism `ρ : G →* Aut W` by automorphisms over `B` preserving `D_W` and `ℐ`, there
  are homomorphisms `G →* Aut W_i`. Applied to the subgroup of all automorphisms of `W` over `B`
  preserving `D_W` and `ℐ`, the homomorphisms `G →* Aut W_i` express the compatibility of
  `γ ↦ γ_i` with composition and identities; applied to `ℤ` and the powers of `γ`, they give the
  automorphisms `γ_i` of a single `γ`.
* The stages of a cobordant sequence are the last schemes of its truncations, so the conclusion of
  `IsLogOrderReductionFunctor.exists_monoidHom_aut_of_eq_some` is written along the recursor of
  `CobordantSequence`: at the empty sequence the action is `ρ`, and at the extension of a sequence
  ending at `W_i` by the blow-up `σ_{i+1} : W_{i+1} ⟶ W_i` along `K^{1/d}` with exceptional
  coordinate `s`, the action `Φ'` on `W_{i+1}` comes with an action `Φ` on `W_i`, given by the
  recursor for the truncated sequence, with every `J_e(K, d)` being `Φ g`-stable,
  `Φ' g ≫ σ_{i+1} = σ_{i+1} ≫ Φ g`, `(Φ' g)^* s = s`, and `Φ' g` preserving the boundary
  `D_{W_{i+1}} = (σ_{i+1}⁻¹(D_{W_i}) ∪ V(s))_red` and commuting with the action of `T_{i+1}`.
* The automorphism `γ_{i+1}` given by `f s^{-e} ↦ γ_i^*(f) s^{-e}` is the unique morphism with
  `γ_{i+1} ≫ σ_{i+1} = σ_{i+1} ≫ γ_i` and `γ_{i+1}^* s = s`: a morphism over `γ_i` fixing `s`
  pulls each homogeneous section `f s^{-e}` back to `γ_i^*(f) s^{-e}`, as `s` is a
  non-zero-divisor. Without `γ_{i+1}^* s = s` a lift of `γ_i` along `σ_{i+1}` is not unique:
  composing a lift with an element of the last factor `𝔾ₘ` of `T_{i+1}` gives a different lift.
* Every `γ_i` lies over `B`, by induction from `γ_0 = γ` lying over `B` and `γ_{i+1}` lying over
  `γ_i`.
  Commuting with the action of `T_i` is the equation `act ∘ (T_i × γ_i) = γ_i ∘ act` in
  `Over (Spec k)`, for the morphism `φ` of `k`-schemes underlying `γ_i`.
* The class of triples `(W, ℐ, a)` may be `𝒞_n` or `𝒞_n^max`, as selected by the Boolean parameter
  of `IsLogOrderReductionFunctor`; `IsLogOrderReductionFunctor.exists_monoidHom_aut_of_eq_some`
  holds for `𝒞_n` and for `𝒞_n^max`.

## References

* [J. Włodarczyk, *Functorial resolution except for toroidal locus. Toroidal compactification*]
-/

public section

open CategoryTheory MonoidalCategory CartesianMonoidalCategory AlgebraicGeometry LaurentPolynomial

universe u v

namespace MMP

private lemma coeff_C_mul_T₀ {A : Type*} [CommRing A] (a : A) (n m : ℤ) :
    (C a * T n).coeff m = if m = n then a else 0 := by
  rw [← single_eq_C_mul_T, AddMonoidAlgebra.coeff_single]
  simp [Finsupp.single_apply, eq_comm]

/-- A Laurent polynomial is the sum of its monomials. -/
private lemma eq_sum_monomials {A : Type*} [CommRing A] (p : A[T;T⁻¹]) :
    p = p.coeff.support.sum (fun n => C (p.coeff n) * T n) := by
  conv_lhs => rw [← AddMonoidAlgebra.sum_single p]
  rw [Finsupp.sum]
  refine Finset.sum_congr rfl fun n _ => ?_
  rw [← single_eq_C_mul_T]

/-- Two ring homomorphisms out of the algebra generated by a submodule `J` of `R[T;T⁻¹]` that is
closed under taking monomials, agreeing on `R` and on `T`, with `T` a non-zero-divisor in the
target, are equal. -/
private lemma adjoin_hom_ext {R : Type*} [CommRing R] (J : Submodule R R[T;T⁻¹])
    (hJ : ∀ p ∈ J, ∀ n : ℤ, (C (p.coeff n) * T n : R[T;T⁻¹]) ∈ J)
    (A : Subalgebra R R[T;T⁻¹]) (hA : A = Algebra.adjoin R (J : Set R[T;T⁻¹]))
    (hT : (T 1 : R[T;T⁻¹]) ∈ A)
    {Γ' : Type*} [CommRing Γ']
    (ψ₁ ψ₂ : A →+* Γ')
    (hR : ∀ r : R, ψ₁ (algebraMap R _ r) = ψ₂ (algebraMap R _ r))
    (hs : ψ₁ ⟨T 1, hT⟩ = ψ₂ ⟨T 1, hT⟩)
    (hnzd : ∀ t : Γ', ψ₁ ⟨T 1, hT⟩ * t = 0 → t = 0) : ψ₁ = ψ₂ := by
  obtain ⟨s, hs_def⟩ : ∃ s : A, s = ⟨T 1, hT⟩ := ⟨_, rfl⟩
  rw [← hs_def] at hs hnzd
  obtain ⟨S, hS⟩ : ∃ S : Subring A, S = RingHom.eqLocus ψ₁ ψ₂ := ⟨_, rfl⟩
  have hRS : ∀ r : R, algebraMap R A r ∈ S := fun r => by rw [hS]; exact hR r
  have hsS : s ∈ S := by rw [hS]; exact hs
  have hadd : ∀ x y : A, (∃ N : ℕ, s ^ N * x ∈ S) → (∃ N : ℕ, s ^ N * y ∈ S) →
      ∃ N : ℕ, s ^ N * (x + y) ∈ S := by
    rintro x y ⟨N₁, h₁⟩ ⟨N₂, h₂⟩
    refine ⟨N₁ + N₂, ?_⟩
    have e1 : s ^ (N₁ + N₂) * x = s ^ N₂ * (s ^ N₁ * x) := by rw [pow_add]; ring
    have e2 : s ^ (N₁ + N₂) * y = s ^ N₁ * (s ^ N₂ * y) := by rw [pow_add]; ring
    rw [mul_add, e1, e2]
    exact S.add_mem (S.mul_mem (S.pow_mem hsS _) h₁) (S.mul_mem (S.pow_mem hsS _) h₂)
  have hmul : ∀ x y : A, (∃ N : ℕ, s ^ N * x ∈ S) → (∃ N : ℕ, s ^ N * y ∈ S) →
      ∃ N : ℕ, s ^ N * (x * y) ∈ S := by
    rintro x y ⟨N₁, h₁⟩ ⟨N₂, h₂⟩
    refine ⟨N₁ + N₂, ?_⟩
    have e1 : s ^ (N₁ + N₂) * (x * y) = (s ^ N₁ * x) * (s ^ N₂ * y) := by rw [pow_add]; ring
    rw [e1]
    exact S.mul_mem h₁ h₂
  have hmono : ∀ (n : ℤ) (c : R) (h : (C c * T n : R[T;T⁻¹]) ∈ A),
      ∃ N : ℕ, s ^ N * (⟨C c * T n, h⟩ : A) ∈ S := by
    intro n c h
    by_cases hn : 0 ≤ n
    · refine ⟨0, ?_⟩
      rw [pow_zero, one_mul]
      have : (⟨C c * T n, h⟩ : A) = algebraMap R A c * s ^ n.toNat := by
        apply Subtype.ext
        simp only [Subalgebra.coe_mul, Subalgebra.coe_pow, hs_def]
        rw [T_pow, mul_one, Int.toNat_of_nonneg hn]
        rfl
      rw [this]
      exact S.mul_mem (hRS c) (S.pow_mem hsS _)
    · refine ⟨(-n).toNat, ?_⟩
      have : s ^ (-n).toNat * (⟨C c * T n, h⟩ : A) = algebraMap R A c := by
        apply Subtype.ext
        simp only [Subalgebra.coe_mul, Subalgebra.coe_pow, hs_def]
        rw [T_pow, mul_one, Int.toNat_of_nonneg (by omega), ← mul_assoc, mul_comm (T _),
          mul_assoc, ← T_add]
        simp
      rw [this]
      exact hRS c
  have key : ∀ (p : R[T;T⁻¹]) (hp : p ∈ A), ∃ N : ℕ, s ^ N * (⟨p, hp⟩ : A) ∈ S := by
    intro p hp
    subst hA
    induction hp using Algebra.adjoin_induction with
    | mem x hx =>
      have hm : ∀ n, (C (x.coeff n) * T n : R[T;T⁻¹]) ∈ Algebra.adjoin R (J : Set R[T;T⁻¹]) :=
        fun n => Algebra.subset_adjoin (hJ x hx n)
      let m : ℤ → Algebra.adjoin R (J : Set R[T;T⁻¹]) := fun n => ⟨C (x.coeff n) * T n, hm n⟩
      have hsum : ∀ t : Finset ℤ, ∃ N : ℕ, s ^ N * (t.sum m) ∈ S := by
        intro t
        induction t using Finset.induction_on with
        | empty => exact ⟨0, by simp [S.zero_mem]⟩
        | insert a t ha ih =>
          rw [Finset.sum_insert ha]
          exact hadd _ _ (hmono _ _ _) ih
      have : (⟨x, Algebra.subset_adjoin hx⟩ : Algebra.adjoin R (J : Set R[T;T⁻¹])) =
          x.coeff.support.sum m := by
        apply Subtype.ext
        have h := map_sum (Algebra.adjoin R (J : Set R[T;T⁻¹])).val m x.coeff.support
        exact (eq_sum_monomials x).trans h.symm
      rw [this]
      exact hsum _
    | algebraMap r => exact ⟨0, by rw [pow_zero, one_mul]; exact hRS r⟩
    | add x y hx hy hx' hy' => exact hadd ⟨x, hx⟩ ⟨y, hy⟩ hx' hy'
    | mul x y hx hy hx' hy' => exact hmul ⟨x, hx⟩ ⟨y, hy⟩ hx' hy'
  ext ⟨p, hp⟩
  obtain ⟨N, hN⟩ := key p hp
  have hN' : ψ₁ (s ^ N * ⟨p, hp⟩) = ψ₂ (s ^ N * ⟨p, hp⟩) := by rw [hS] at hN; exact hN
  rw [map_mul, map_mul, map_pow, map_pow, ← hs] at hN'
  have h0 : ψ₁ s ^ N * (ψ₁ ⟨p, hp⟩ - ψ₂ ⟨p, hp⟩) = 0 := by
    rw [mul_sub, hN', sub_self]
  have : ∀ k : ℕ, ∀ t : Γ', ψ₁ s ^ k * t = 0 → t = 0 := by
    intro k
    induction k with
    | zero => intro t ht; simpa using ht
    | succ k ih =>
      intro t ht
      apply ih
      apply hnzd
      rw [← ht]; ring
  exact sub_eq_zero.1 (this N _ h0)

private lemma appTop_specMap_inv {A B : Type u} [CommRing A] [CommRing B] (Φ : A →+* B) (x : A) :
    (Spec.map (CommRingCat.ofHom Φ)).appTop ((Scheme.ΓSpecIso (.of A)).inv x) =
      (Scheme.ΓSpecIso (.of B)).inv (Φ x) := by
  have h := Scheme.ΓSpecIso_naturality (CommRingCat.ofHom Φ)
  have h2 : (Spec.map (CommRingCat.ofHom Φ)).appTop =
      ((Scheme.ΓSpecIso (.of A)).hom ≫ CommRingCat.ofHom Φ) ≫ (Scheme.ΓSpecIso (.of B)).inv :=
    (Iso.eq_comp_inv _).2 h
  rw [h2]
  simp only [ConcreteCategory.comp_apply, Iso.inv_hom_id_apply]
  rfl

/-- Two morphisms into `Spec A` agreeing on all `inv a` coincide. -/
private lemma hom_ext_spec_appTop {A : Type u} [CommRing A] {P : Scheme.{u}}
    {f g : P ⟶ Spec (.of A)}
    (h : ∀ a : A, f.appTop ((Scheme.ΓSpecIso (.of A)).inv a) =
      g.appTop ((Scheme.ΓSpecIso (.of A)).inv a)) : f = g := by
  apply ext_to_Spec
  ext a
  exact h a

/-- The ring homomorphism `A → Γ(P, ⊤)` of a morphism `P ⟶ Spec A`. -/
private noncomputable def specHomRing {A : Type u} [CommRing A] {P : Scheme.{u}}
    (f : P ⟶ Spec (.of A)) : A →+* Γ(P, ⊤) :=
  f.appTop.hom.comp (Scheme.ΓSpecIso (.of A)).inv.hom

private lemma specHomRing_apply {A : Type u} [CommRing A] {P : Scheme.{u}}
    (f : P ⟶ Spec (.of A)) (a : A) :
    specHomRing f a = f.appTop ((Scheme.ΓSpecIso (.of A)).inv a) := rfl

private lemma specHomRing_algebraMap {R A : Type u} [CommRing R] [CommRing A] [Algebra R A]
    {P : Scheme.{u}} (H : P ⟶ Spec (.of A)) (r : R) :
    specHomRing H (algebraMap R A r) =
      (H ≫ Spec.map (CommRingCat.ofHom (algebraMap R A))).appTop
        ((Scheme.ΓSpecIso (.of R)).inv r) := by
  rw [specHomRing_apply, Scheme.Hom.comp_appTop]
  change H.appTop _ = H.appTop ((Spec.map (CommRingCat.ofHom (algebraMap R A))).appTop _)
  rw [appTop_specMap_inv]

private lemma weightedReesAlgebra_monomial {X : Scheme.{u}} (K : X.IdealSheafData) (d : ℕ)
    (U : X.affineOpens) : ∀ p ∈ weightedReesAlgebra K d U, ∀ n : ℤ,
      (C (p.coeff n) * T n : Γ(X, U)[T;T⁻¹]) ∈ weightedReesAlgebra K d U := by
  intro p hp n e
  rw [coeff_C_mul_T₀]
  split_ifs with h
  · have := hp (-n)
    rw [← h] at this ⊢
    simpa using this
  · exact zero_mem _

/-- Uniqueness of the morphisms into the chart `σ⁻¹(U₀) ⊆ Spec A(J)(U₀)` of a cobordant blow-up:
two morphisms into `σ⁻¹(U₀)` which agree after composing with `σ` and pull back `s` to the same
section, a non-zero-divisor, are equal. -/
private lemma chart_hom_ext {X U : Scheme.{u}} (σ : X ⟶ U) (s : Γ(X, ⊤)) (K : U.IdealSheafData)
    (d : ℕ) (U₀ : U.affineOpens)
    (j : (σ ⁻¹ᵁ U₀.1).toScheme ⟶ Spec (.of (Algebra.adjoin Γ(U, U₀)
      (weightedReesAlgebra K d U₀ : Set Γ(U, U₀)[T;T⁻¹]))))
    [IsOpenImmersion j]
    (hcomp : σ ∣_ U₀.1 ≫ U₀.2.isoSpec.hom = j ≫ Spec.map (CommRingCat.ofHom (algebraMap Γ(U, U₀)
      (Algebra.adjoin Γ(U, U₀) (weightedReesAlgebra K d U₀ : Set Γ(U, U₀)[T;T⁻¹])))))
    (hx : ∃ x : Algebra.adjoin Γ(U, U₀) (weightedReesAlgebra K d U₀ : Set Γ(U, U₀)[T;T⁻¹]),
      (x : Γ(U, U₀)[T;T⁻¹]) = T 1 ∧
        j.appTop ((Scheme.ΓSpecIso (.of _)).inv x) = (σ ⁻¹ᵁ U₀.1).ι.appTop s)
    {P : Scheme.{u}} (F G : P ⟶ (σ ⁻¹ᵁ U₀.1).toScheme)
    (h1 : F ≫ σ ∣_ U₀.1 = G ≫ σ ∣_ U₀.1)
    (h2 : F.appTop ((σ ⁻¹ᵁ U₀.1).ι.appTop s) = G.appTop ((σ ⁻¹ᵁ U₀.1).ι.appTop s))
    (hnzd : ∀ t : Γ(P, ⊤), F.appTop ((σ ⁻¹ᵁ U₀.1).ι.appTop s) * t = 0 → t = 0) : F = G := by
  rw [← cancel_mono j]
  apply hom_ext_spec_appTop
  intro a
  obtain ⟨x, hx1, hx2⟩ := hx
  have hT : (T 1 : Γ(U, U₀)[T;T⁻¹]) ∈ Algebra.adjoin Γ(U, U₀)
      (weightedReesAlgebra K d U₀ : Set Γ(U, U₀)[T;T⁻¹]) := hx1 ▸ x.2
  have hxe : x = ⟨T 1, hT⟩ := Subtype.ext hx1
  subst hxe
  have e : ∀ H : P ⟶ (σ ⁻¹ᵁ U₀.1).toScheme, specHomRing (H ≫ j)
      (⟨T 1, hT⟩ : Algebra.adjoin Γ(U, U₀) (weightedReesAlgebra K d U₀ : Set Γ(U, U₀)[T;T⁻¹])) =
      H.appTop ((σ ⁻¹ᵁ U₀.1).ι.appTop s) := by
    intro H
    rw [specHomRing_apply, Scheme.Hom.comp_appTop]
    simp only [ConcreteCategory.comp_apply]
    rw [hx2]
  have key := adjoin_hom_ext (weightedReesAlgebra K d U₀) (weightedReesAlgebra_monomial K d U₀) _
    rfl hT (specHomRing (F ≫ j)) (specHomRing (G ≫ j)) ?_ ?_ ?_
  · exact RingHom.congr_fun key a
  · intro r
    rw [specHomRing_algebraMap, specHomRing_algebraMap, Category.assoc, Category.assoc, ← hcomp,
      ← Category.assoc, h1, Category.assoc]
  · rw [e, e]
    exact h2
  · intro t ht
    apply hnzd
    rwa [e] at ht

private lemma comp_appTop_apply {X Y Z : Scheme.{u}} (f : X ⟶ Y) (g : Y ⟶ Z) (x : Γ(Z, ⊤)) :
    (f ≫ g).appTop x = f.appTop (g.appTop x) := by
  rw [Scheme.Hom.comp_appTop]; rfl

private lemma appLE_top_top {X Y : Scheme.{u}} (f : X ⟶ Y) (e : (⊤ : X.Opens) ≤ f ⁻¹ᵁ ⊤) :
    f.appLE ⊤ ⊤ e = f.appTop := by
  unfold Scheme.Hom.appLE
  have : (homOfLE e).op = 𝟙 (Opposite.op ⊤) := rfl
  rw [this]
  simp
  rfl

private lemma ι_appTop_eq {Z : Scheme.{u}} (O : Z.Opens) (v : Γ(Z, ⊤)) :
    O.ι.appTop v = O.topIso.inv (Z.presheaf.map (homOfLE (le_top : O ≤ ⊤)).op v) := by
  have h1 := Scheme.Hom.map_appLE O.ι (U := O) (U' := ⊤) (V := ⊤) (by simp)
    (homOfLE (le_top : O ≤ ⊤)).op
  have e2 : Scheme.Hom.appLE O.ι O ⊤ (by simp) = O.topIso.inv := by
    rw [Scheme.Opens.ι_appLE, Scheme.Opens.topIso_inv]; rfl
  rw [e2] at h1
  have e4 := appLE_top_top O.ι (by simp)
  erw [e4] at h1
  have h2 := congrArg (fun F : Γ(Z, ⊤) ⟶ Γ(↑O, ⊤) => ConcreteCategory.hom F v) h1
  simp only [ConcreteCategory.comp_apply] at h2
  exact h2.symm

/-- **Uniqueness of morphisms into a cobordant blow-up.** Two morphisms `u, v : P ⟶ W'` into the
cobordant blow-up `σ : W' ⟶ W` with the same composite with `σ` and the same pull-back of the
exceptional coordinate `s`, which is a non-zero-divisor on the sections over every open of `P`,
are equal. -/
private theorem IsCobordantBlowup.hom_ext_of_nzd {k : Type u} [Field k] {W W' : Scheme.{u}}
    {p : W ⟶ Spec (.of k)} {K : W.IdealSheafData} {d : ℕ} {σ : W' ⟶ W} {s : Γ(W', ⊤)}
    [ModObj ((Spec (.of k[T;T⁻¹])).asOver (Spec (.of k))) (Over.mk (σ ≫ p))]
    (hσ : IsCobordantBlowup p K d σ s) {P : Scheme.{u}} (u v : P ⟶ W')
    (h1 : u ≫ σ = v ≫ σ) (h2 : u.appTop s = v.appTop s)
    (hnzd : ∀ (V : P.Opens) (t : Γ(P, V)),
      P.presheaf.map (homOfLE (le_top : V ≤ ⊤)).op (u.appTop s) * t = 0 → t = 0) : u = v := by
  let O : W.affineOpens → P.Opens := fun U₀ => u ⁻¹ᵁ (σ ⁻¹ᵁ U₀.1)
  have hcov : TopologicalSpace.IsOpenCover O := by
    refine TopologicalSpace.IsOpenCover.mk ?_
    rw [eq_top_iff]
    intro x _
    obtain ⟨_, ⟨V, hV, rfl⟩, hxV, -⟩ := W.isBasis_affineOpens.exists_subset_of_mem_open
      (Set.mem_univ (σ (u x))) isOpen_univ
    rw [TopologicalSpace.Opens.mem_iSup]
    exact ⟨⟨V, hV⟩, hxV⟩
  refine (P.openCoverOfIsOpenCover O hcov).hom_ext u v fun U₀ => ?_
  obtain ⟨j, hj, -, hcomp, hx, -⟩ := hσ.exists_chart U₀
  have hle : O U₀ ≤ u ⁻¹ᵁ (σ ⁻¹ᵁ U₀.1) := le_rfl
  have hle' : O U₀ ≤ v ⁻¹ᵁ (σ ⁻¹ᵁ U₀.1) := by
    intro x hx
    show (v ≫ σ) x ∈ U₀.1
    rw [← h1]
    exact hx
  have hu := Scheme.Hom.resLE_comp_ι u hle
  have hv := Scheme.Hom.resLE_comp_ι v hle'
  have hmain : u.resLE (σ ⁻¹ᵁ U₀.1) (O U₀) hle = v.resLE (σ ⁻¹ᵁ U₀.1) (O U₀) hle' := by
    refine chart_hom_ext σ s K d U₀ j hcomp hx _ _ ?_ ?_ ?_
    · rw [← cancel_mono U₀.1.ι, Category.assoc, Category.assoc, morphismRestrict_ι,
        ← Category.assoc, ← Category.assoc, hu, hv, Category.assoc, Category.assoc, h1]
    · rw [← comp_appTop_apply, ← comp_appTop_apply, hu, hv, comp_appTop_apply, comp_appTop_apply,
        h2]
    · intro t ht
      rw [← comp_appTop_apply, hu, comp_appTop_apply, ι_appTop_eq] at ht
      have h3 := congrArg (O U₀).topIso.hom.hom ht
      rw [map_mul, map_zero, Iso.inv_hom_id_apply] at h3
      have h4 := hnzd (O U₀) _ h3
      have h5 := congrArg (O U₀).topIso.inv.hom h4
      rw [map_zero, Iso.hom_inv_id_apply] at h5
      exact h5
  show (O U₀).ι ≫ u = (O U₀).ι ≫ v
  rw [← hu, ← hv, hmain]

/-- `T` is a non-zero-divisor of a subalgebra of `R[T;T⁻¹]` containing it. -/
private lemma T_isSMulRegular {R : Type*} [CommRing R] (A : Subalgebra R R[T;T⁻¹])
    (hT : (T 1 : R[T;T⁻¹]) ∈ A) : IsSMulRegular A (⟨T 1, hT⟩ : A) := by
  intro a b h
  apply Subtype.ext
  have h' : (T 1 : R[T;T⁻¹]) * a.1 = T 1 * b.1 := congrArg Subtype.val h
  have h2 := congrArg (fun z => (T (-1) : R[T;T⁻¹]) * z) h'
  have e : (T (-1) : R[T;T⁻¹]) * T 1 = 1 := by rw [← T_add]; simp
  simp only [← mul_assoc, e, one_mul] at h2
  exact h2

/-- A non-zero-divisor of `A` stays a non-zero-divisor on the global sections of a flat scheme
over `Spec A`. -/
private lemma isSMulRegular_appTop_of_flat {A : Type u} [CommRing A] {P : Scheme.{u}}
    (j : P ⟶ Spec (.of A)) [Flat j] {s : A} (hs : IsSMulRegular A s) (t : Γ(P, ⊤))
    (ht : j.appTop ((Scheme.ΓSpecIso (.of A)).inv s) * t = 0) : t = 0 := by
  have key : ∀ W : P.affineOpens, P.presheaf.map (homOfLE (le_top : W.1 ≤ ⊤)).op t = 0 := by
    intro W
    have hfl := HasRingHomProperty.appLE @Flat j inferInstance ⟨⊤, isAffineOpen_top _⟩ W
      (by simp)
    letI : Algebra Γ(Spec (.of A), ⊤) Γ(P, W.1) :=
      (j.appLE ⊤ W.1 (by simp)).hom.toAlgebra
    haveI : Module.Flat Γ(Spec (.of A), ⊤) Γ(P, W.1) := hfl
    have hreg : IsSMulRegular Γ(Spec (.of A), ⊤) ((Scheme.ΓSpecIso (.of A)).inv s) := by
      intro a b hab
      let e := (Scheme.ΓSpecIso (.of A)).commRingCatIsoToRingEquiv
      have h1 : e ((Scheme.ΓSpecIso (.of A)).inv s) = s :=
        (Scheme.ΓSpecIso (.of A)).inv_hom_id_apply s
      have h2 := congrArg e hab
      simp only [smul_eq_mul, map_mul, h1] at h2
      exact e.injective (hs h2)
    have h3 := hreg.of_flat (S := Γ(P, W.1))
    have h4 : (algebraMap Γ(Spec (.of A), ⊤) Γ(P, W.1))
        ((Scheme.ΓSpecIso (.of A)).inv s) =
        P.presheaf.map (homOfLE (le_top : W.1 ≤ ⊤)).op
          (j.appTop ((Scheme.ΓSpecIso (.of A)).inv s)) := rfl
    rw [h4] at h3
    refine h3 ?_
    simp only [smul_eq_mul, mul_zero]
    rw [← map_mul, ht, map_zero]
  refine TopCat.Presheaf.section_ext P.sheaf ⊤ t 0 fun x hx => ?_
  obtain ⟨_, ⟨W, hW, rfl⟩, hxW, -⟩ := P.isBasis_affineOpens.exists_subset_of_mem_open
    (Set.mem_univ x) isOpen_univ
  have h5 := key ⟨W, hW⟩
  have h6 := TopCat.Presheaf.germ_res_apply P.presheaf (homOfLE (le_top : W ≤ ⊤)) x hxW t
  rw [h5, map_zero] at h6
  rw [map_zero]
  exact h6.symm

/-- The exceptional coordinate of a cobordant blow-up is a non-zero-divisor on the sections over
every open. -/
private theorem IsCobordantBlowup.sReg {k : Type u} [Field k] {W W' : Scheme.{u}}
    {p : W ⟶ Spec (.of k)} {K : W.IdealSheafData} {d : ℕ} {σ : W' ⟶ W} {s : Γ(W', ⊤)}
    [ModObj ((Spec (.of k[T;T⁻¹])).asOver (Spec (.of k))) (Over.mk (σ ≫ p))]
    (hσ : IsCobordantBlowup p K d σ s) (O : W'.Opens) (t : Γ(W', O))
    (ht : W'.presheaf.map (homOfLE (le_top : O ≤ ⊤)).op s * t = 0) : t = 0 := by
  have hcov : (O : W'.Opens) ≤ iSup (fun U₀ : W.affineOpens => O ⊓ σ ⁻¹ᵁ U₀.1) := by
    intro x hx
    obtain ⟨_, ⟨V, hV, rfl⟩, hxV, -⟩ := W.isBasis_affineOpens.exists_subset_of_mem_open
      (Set.mem_univ (σ x)) isOpen_univ
    rw [TopologicalSpace.Opens.mem_iSup]
    exact ⟨⟨V, hV⟩, hx, hxV⟩
  refine TopCat.Sheaf.eq_of_locally_eq' W'.sheaf (fun U₀ : W.affineOpens => O ⊓ σ ⁻¹ᵁ U₀.1) O
    (fun U₀ => homOfLE inf_le_left) hcov t 0 fun U₀ => ?_
  rw [map_zero]
  obtain ⟨j₀, hj₀, -, hcomp, hx, -⟩ := hσ.exists_chart U₀
  set O' : W'.Opens := O ⊓ σ ⁻¹ᵁ U₀.1 with hO'
  have hle : O' ≤ σ ⁻¹ᵁ U₀.1 := inf_le_right
  let j' : O'.toScheme ⟶ Spec (.of (Algebra.adjoin Γ(W, U₀)
      (weightedReesAlgebra K d U₀ : Set Γ(W, U₀)[T;T⁻¹]))) := W'.homOfLE hle ≫ j₀
  haveI : Flat j' := inferInstance
  obtain ⟨x, hx1, hxs⟩ := hx
  have hT : (T 1 : Γ(W, U₀)[T;T⁻¹]) ∈ Algebra.adjoin Γ(W, U₀)
      (weightedReesAlgebra K d U₀ : Set Γ(W, U₀)[T;T⁻¹]) := hx1 ▸ x.2
  have hxT : x = ⟨T 1, hT⟩ := Subtype.ext hx1
  subst hxT
  have hreg := T_isSMulRegular _ hT
  set t' : Γ(W', O') := W'.presheaf.map (homOfLE (inf_le_left : O ⊓ σ ⁻¹ᵁ U₀.1 ≤ O)).op t with ht'
  have hres : W'.presheaf.map (homOfLE (inf_le_left : O ⊓ σ ⁻¹ᵁ U₀.1 ≤ O)).op
      (W'.presheaf.map (homOfLE (le_top : O ≤ ⊤)).op s) =
      W'.presheaf.map (homOfLE (le_top : O' ≤ ⊤)).op s := by
    rw [← ConcreteCategory.comp_apply, ← Functor.map_comp]; rfl
  have hjs : j'.appTop ((Scheme.ΓSpecIso (.of (Algebra.adjoin Γ(W, U₀)
      (weightedReesAlgebra K d U₀ : Set Γ(W, U₀)[T;T⁻¹])))).inv ⟨T 1, hT⟩) =
      O'.topIso.inv (W'.presheaf.map (homOfLE (le_top : O' ≤ ⊤)).op s) := by
    have hA : O'.ι.appTop s = (W'.homOfLE hle).appTop ((σ ⁻¹ᵁ U₀.1).ι.appTop s) := by
      rw [← comp_appTop_apply, Scheme.homOfLE_ι]
    rw [← hxs, ← comp_appTop_apply, ι_appTop_eq] at hA
    exact hA.symm
  have h0 := isSMulRegular_appTop_of_flat j' hreg (O'.topIso.inv t') (by
    rw [hjs, ← map_mul, ← map_zero O'.topIso.inv.hom]
    congr 1
    rw [← hres, ← map_mul, ht, map_zero])
  have h1 : t' = O'.topIso.hom (O'.topIso.inv t') := (Iso.inv_hom_id_apply _ _).symm
  rw [h0, map_zero] at h1
  exact h1

private lemma app_restrict_top {Z X : Scheme.{u}} (a : Z ⟶ X) (V : X.Opens) (s : Γ(X, ⊤)) :
    a.app V (X.presheaf.map (homOfLE (le_top : V ≤ ⊤)).op s) =
      Z.presheaf.map (homOfLE (le_top : a ⁻¹ᵁ V ≤ ⊤)).op (a.appTop s) := by
  have := a.naturality (homOfLE (le_top : V ≤ ⊤)).op
  have h2 := congrArg (fun F : Γ(X, ⊤) ⟶ Γ(Z, a ⁻¹ᵁ V) => ConcreteCategory.hom F s) this
  simp only [ConcreteCategory.comp_apply] at h2
  exact h2

/-- A non-zero-divisor `s` on the sections over every open of `Y` stays one after pull-back
along a flat morphism `f : P ⟶ Y`. -/
private lemma sReg_of_flat {P Y : Scheme.{u}} (f : P ⟶ Y) [Flat f] (s : Γ(Y, ⊤))
    (hs : ∀ (O : Y.Opens) (t : Γ(Y, O)),
      Y.presheaf.map (homOfLE (le_top : O ≤ ⊤)).op s * t = 0 → t = 0)
    (V : P.Opens) (t : Γ(P, V))
    (ht : P.presheaf.map (homOfLE (le_top : V ≤ ⊤)).op (f.appTop s) * t = 0) : t = 0 := by
  refine TopCat.Presheaf.section_ext P.sheaf V t 0 fun x hx => ?_
  obtain ⟨_, ⟨U', hU', rfl⟩, hxU', -⟩ := Y.isBasis_affineOpens.exists_subset_of_mem_open
    (Set.mem_univ (f x)) isOpen_univ
  obtain ⟨_, ⟨V', hV', rfl⟩, hxV', hV'le⟩ := P.isBasis_affineOpens.exists_subset_of_mem_open
    (show x ∈ ((V ⊓ f ⁻¹ᵁ U' : P.Opens) : Set P) from ⟨hx, hxU'⟩) (V ⊓ f ⁻¹ᵁ U').isOpen
  have hleU : V' ≤ f ⁻¹ᵁ U' := fun y hy => (hV'le hy).2
  have hleV : V' ≤ V := fun y hy => (hV'le hy).1
  have hfl := HasRingHomProperty.appLE @Flat f inferInstance ⟨U', hU'⟩ ⟨V', hV'⟩ hleU
  letI : Algebra Γ(Y, U') Γ(P, V') := (f.appLE U' V' hleU).hom.toAlgebra
  haveI : Module.Flat Γ(Y, U') Γ(P, V') := hfl
  have hreg : IsSMulRegular Γ(Y, U') (Y.presheaf.map (homOfLE (le_top : U' ≤ ⊤)).op s) := by
    intro a b hab
    have : Y.presheaf.map (homOfLE (le_top : U' ≤ ⊤)).op s * (a - b) = 0 := by
      rw [mul_sub]
      exact sub_eq_zero.2 hab
    exact sub_eq_zero.1 (hs U' _ this)
  have h3 := hreg.of_flat (S := Γ(P, V'))
  have h4 : (algebraMap Γ(Y, U') Γ(P, V'))
      (Y.presheaf.map (homOfLE (le_top : U' ≤ ⊤)).op s) =
      P.presheaf.map (homOfLE (le_top : V' ≤ ⊤)).op (f.appTop s) := by
    show f.appLE U' V' hleU _ = _
    rw [Scheme.Hom.appLE]
    simp only [ConcreteCategory.comp_apply]
    rw [app_restrict_top]
    rw [← ConcreteCategory.comp_apply, ← Functor.map_comp]
    rfl
  rw [h4] at h3
  have h5 : P.presheaf.map (homOfLE hleV).op t = 0 := by
    refine h3 ?_
    simp only [smul_eq_mul, mul_zero]
    have := congrArg (P.presheaf.map (homOfLE hleV).op) ht
    rw [map_mul, map_zero] at this
    have e : P.presheaf.map (homOfLE hleV).op
        (P.presheaf.map (homOfLE (le_top : V ≤ ⊤)).op (f.appTop s)) =
        P.presheaf.map (homOfLE (le_top : V' ≤ ⊤)).op (f.appTop s) := by
      rw [← ConcreteCategory.comp_apply, ← Functor.map_comp]; rfl
    rwa [e] at this
  have h6 := TopCat.Presheaf.germ_res_apply P.presheaf (homOfLE hleV) x hxV' t
  rw [h5, map_zero] at h6
  rw [map_zero]
  exact h6.symm

/-- The support of an intersection of ideal sheaves is the union of the supports. -/
private theorem mem_support_inf_iff {X : Scheme.{u}} (I J : X.IdealSheafData) (x : X) :
    x ∈ (I ⊓ J).support ↔ x ∈ I.support ∨ x ∈ J.support := by
  obtain ⟨_, ⟨U, hU, rfl⟩, hxU, -⟩ := X.isBasis_affineOpens.exists_subset_of_mem_open
    (Set.mem_univ x) isOpen_univ
  have h1 := fun K : X.IdealSheafData =>
    Scheme.IdealSheafData.mem_support_iff_of_mem (I := K) (U := ⟨U, hU⟩) hxU
  rw [h1, h1, h1, Scheme.IdealSheafData.ideal_inf]
  have := Scheme.zeroLocus_inf X (I.ideal ⟨U, hU⟩) (J.ideal ⟨U, hU⟩)
  rw [← Set.mem_union, ← this]
  rfl

private lemma mem_support_comap {X Y : Scheme.{u}} (I : Y.IdealSheafData) (f : X ⟶ Y) (x : X) :
    x ∈ (I.comap f).support ↔ f x ∈ I.support := by
  rw [Scheme.IdealSheafData.support_comap]
  rfl

/-- The boundary `(σ⁻¹(D) ∪ V(s))_red` is mapped into itself by a morphism `h₂` over `h₁`,
which preserves `D` and fixes `s`. -/
private lemma boundary_comap_le {X₁ X₂ : Scheme.{u}} (D : X₁.IdealSheafData) (σ : X₂ ⟶ X₁)
    (s : Γ(X₂, ⊤)) (h₁ : X₁ ⟶ X₁) (h₂ : X₂ ⟶ X₂) (hD : D.comap h₁ = D)
    (hσ : h₂ ≫ σ = σ ≫ h₁) (hs : h₂.appTop s = s) :
    ((D.comap σ ⊓ Scheme.IdealSheafData.ofIdealTop (Ideal.span {s})).radical).comap h₂ ≤
      (D.comap σ ⊓ Scheme.IdealSheafData.ofIdealTop (Ideal.span {s})).radical := by
  set I := D.comap σ ⊓ Scheme.IdealSheafData.ofIdealTop (Ideal.span {s}) with hI
  have hR : I.radical = Scheme.IdealSheafData.vanishingIdeal I.support :=
    Scheme.IdealSheafData.vanishingIdeal_support.symm
  rw [hR, ← Scheme.IdealSheafData.le_support_iff_le_vanishingIdeal]
  intro x hx
  rw [mem_support_comap]
  rw [← SetLike.mem_coe, Scheme.IdealSheafData.coe_support_vanishingIdeal, SetLike.mem_coe]
  have hz : ∀ y : X₂, σ (h₂ y) = h₁ (σ y) := fun y =>
    congrArg (fun F : X₂ ⟶ X₁ => F.base y) hσ
  have hzl : h₂ ⁻¹' X₂.zeroLocus ((Ideal.span {s} : Ideal Γ(X₂, ⊤)) : Set Γ(X₂, ⊤)) =
      X₂.zeroLocus ((Ideal.span {s} : Ideal Γ(X₂, ⊤)) : Set Γ(X₂, ⊤)) := by
    rw [Scheme.zeroLocus_span, Scheme.preimage_zeroLocus, Set.image_singleton]
    change X₂.zeroLocus {h₂.appTop s} = _
    rw [hs]
  rcases (mem_support_inf_iff _ _ x).1 hx with h | h
  · refine (mem_support_inf_iff _ _ _).2 (Or.inl ?_)
    rw [mem_support_comap] at h ⊢
    rw [hz]
    have := mem_support_comap D h₁ (σ x)
    rw [hD] at this
    exact this.1 h
  · refine (mem_support_inf_iff _ _ _).2 (Or.inr ?_)
    rw [← SetLike.mem_coe, Scheme.IdealSheafData.coe_support_ofIdealTop] at h ⊢
    rw [← hzl] at h
    exact h

/-- The torus `T_n = 𝔾ₘⁿ`. -/
private noncomputable abbrev torus (k : Type u) [Field k] (n : ℕ) : Mon (Over (Spec (.of k))) :=
  Nat.rec (motive := fun _ ↦ Mon (Over (Spec (.of k)))) (𝟙_ _)
    (fun _ G ↦ G ⊗ Mon.mk ((Spec (.of k[T;T⁻¹])).asOver (Spec (.of k)))) n

/-- A reduced pullback is never longer than the sequence it is the pullback of. -/
private theorem IsReducedPullback_length_le {k : Type u} [Field k] {B W B' Y : Scheme.{u}}
    {sB : B ⟶ Spec (.of k)} {DB : Mori.Divisor B} {f : W ⟶ B} {DW : W.IdealSheafData}
    {sB' : B' ⟶ Spec (.of k)} {DB' : Mori.Divisor B'} {fY : Y ⟶ B'} {DY : Y.IdealSheafData}
    {g : Y ⟶ W} {n : ℕ} {X : Scheme.{u}} {fX : X ⟶ B} {DX : X.IdealSheafData}
    {act : ModObj (torus k n).X (Over.mk (fX ≫ sB))} {s : Fin n → Γ(X, ⊤)}
    {S : CobordantSequence sB DB f DW n X fX DX act s} {l : Fin n → Label}
    {m : ℕ} {Z : Scheme.{u}} {fZ : Z ⟶ B'} {DZ : Z.IdealSheafData}
    {actZ : ModObj (torus k m).X (Over.mk (fZ ≫ sB'))} {t : Fin m → Γ(Z, ⊤)}
    {S' : CobordantSequence sB' DB' fY DY m Z fZ DZ actZ t} {l' : Fin m → Label} {h : Z ⟶ X}
    (H : CobordantSequence.IsReducedPullback g S l S' l' h) : m ≤ n := by
  induction H
  all_goals omega

/-- The relation "`(S₂, l₂)` is equal to `(S₁, l₁)` through `φ`", written by the recursor. -/
private abbrev EqR {k : Type u} [Field k] {B W₀ : Scheme.{u}} {sB : B ⟶ Spec (.of k)}
    {DB : Mori.Divisor B} {f₀ : W₀ ⟶ B} {D₀ : W₀.IdealSheafData}
    {n₁ : ℕ} {X₁ : Scheme.{u}} {fX₁ : X₁ ⟶ B} {DX₁ : X₁.IdealSheafData}
    {act₁ : ModObj (torus k n₁).X (Over.mk (fX₁ ≫ sB))} {t₁ : Fin n₁ → Γ(X₁, ⊤)}
    (S₁ : CobordantSequence sB DB f₀ D₀ n₁ X₁ fX₁ DX₁ act₁ t₁) (l₁ : Fin n₁ → Label)
    {n₂ : ℕ} {X₂ : Scheme.{u}} {fX₂ : X₂ ⟶ B} {DX₂ : X₂.IdealSheafData}
    {act₂ : ModObj (torus k n₂).X (Over.mk (fX₂ ≫ sB))} {t₂ : Fin n₂ → Γ(X₂, ⊤)}
    (S₂ : CobordantSequence sB DB f₀ D₀ n₂ X₂ fX₂ DX₂ act₂ t₂) (l₂ : Fin n₂ → Label)
    (φ : X₂ ⟶ X₁) : Prop :=
  CobordantSequence.rec
    (motive := fun n₁ X₁ _ _ _ _ _ ↦ (Fin n₁ → Label) →
      ∀ (n₂ : ℕ) (X₂ : Scheme.{u}) (fX₂ : X₂ ⟶ B) (DX₂ : X₂.IdealSheafData)
        (act₂ : ModObj (torus k n₂).X (Over.mk (fX₂ ≫ sB)))
        (t₂ : Fin n₂ → Γ(X₂, ⊤)),
        CobordantSequence sB DB f₀ D₀ n₂ X₂ fX₂ DX₂ act₂ t₂ → (Fin n₂ → Label) →
          (X₂ ⟶ X₁) → Prop)
    (fun _ _ _ _ _ _ _ _ S₂ _ φ ↦
      CobordantSequence.rec (motive := fun _ X₂ _ _ _ _ _ ↦ (X₂ ⟶ W₀) → Prop)
        (fun _ φ ↦ φ = 𝟙 W₀)
        (fun {_ _ _ _ _ _} _ _ _ _ _ _ {_} _ _ _ _ _ _ _ _ _ _ ↦ False) S₂ φ)
    (fun {n₁ X₁₀ _ _ _ _} _ K₁ d₁ _ _ _ {X₁} σ₁ s₁ _ _ _ _ _ _ ih l₁ _ _ _ _ _ _ S₂ l₂ φ ↦
      CobordantSequence.rec
        (motive := fun n₂ X₂ _ _ _ _ _ ↦ (Fin n₂ → Label) → (X₂ ⟶ X₁) → Prop)
        (fun _ _ _ ↦ False)
        (fun {m X₂₀ fX₂₀ DX₂₀ act₂₀ t₂₀} S₂₀ K₂ d₂ _ _ _ {_} σ₂ s₂ _ _ _ _ _ _ _ l₂ φ ↦
          l₁ (Fin.last n₁) = l₂ (Fin.last m) ∧
          ∃ φ₀ : X₂₀ ⟶ X₁₀,
            ih (Fin.init l₁) m X₂₀ fX₂₀ DX₂₀ act₂₀ t₂₀ S₂₀ (Fin.init l₂) φ₀ ∧
            (∀ e : ℤ,
              (weightedSectionIdeal K₁ d₁ e).comap φ₀ = weightedSectionIdeal K₂ d₂ e) ∧
            IsIso φ ∧ φ ≫ σ₁ = σ₂ ≫ φ₀ ∧ φ.appTop s₁ = s₂)
        S₂ l₂ φ)
    S₁ l₁ n₂ X₂ fX₂ DX₂ act₂ t₂ S₂ l₂ φ

/-- The relation "`S₂` is the pullback of `S₁` along `γ : W ⟶ W` up to the ideals of sections,
through `φ`": two sequences on `W` (with possibly different structure data), compared step by
step through morphisms of stages lying over `γ` on `W`, matching the blow-ups, the exceptional
coordinates and the ideals of sections of the centres. -/
private def PullRel {k : Type u} [Field k] {B W : Scheme.{u}} {sB : B ⟶ Spec (.of k)}
    {DB : Mori.Divisor B} {f f' : W ⟶ B} {DW DW' : W.IdealSheafData} (γ : W ⟶ W)
    {n₁ : ℕ} {X₁ : Scheme.{u}} {fX₁ : X₁ ⟶ B} {DX₁ : X₁.IdealSheafData}
    {act₁ : ModObj (torus k n₁).X (Over.mk (fX₁ ≫ sB))} {t₁ : Fin n₁ → Γ(X₁, ⊤)}
    (S₁ : CobordantSequence sB DB f DW n₁ X₁ fX₁ DX₁ act₁ t₁)
    {n₂ : ℕ} {X₂ : Scheme.{u}} {fX₂ : X₂ ⟶ B} {DX₂ : X₂.IdealSheafData}
    {act₂ : ModObj (torus k n₂).X (Over.mk (fX₂ ≫ sB))} {t₂ : Fin n₂ → Γ(X₂, ⊤)}
    (S₂ : CobordantSequence sB DB f' DW' n₂ X₂ fX₂ DX₂ act₂ t₂) (φ : X₂ ⟶ X₁) : Prop :=
  CobordantSequence.rec
    (motive := fun _ X₁ _ _ _ _ _ ↦
      ∀ (n₂ : ℕ) (X₂ : Scheme.{u}) (fX₂ : X₂ ⟶ B) (DX₂ : X₂.IdealSheafData)
        (act₂ : ModObj (torus k n₂).X (Over.mk (fX₂ ≫ sB)))
        (t₂ : Fin n₂ → Γ(X₂, ⊤)),
        CobordantSequence sB DB f' DW' n₂ X₂ fX₂ DX₂ act₂ t₂ → (X₂ ⟶ X₁) → Prop)
    (fun _ _ _ _ _ _ _ S₂ φ ↦
      CobordantSequence.rec (motive := fun _ X₂ _ _ _ _ _ ↦ (X₂ ⟶ W) → Prop)
        (fun _ φ ↦ φ = γ)
        (fun {_ _ _ _ _ _} _ _ _ _ _ _ {_} _ _ _ _ _ _ _ _ _ _ ↦ False) S₂ φ)
    (fun {_ X₁₀ _ _ _ _} _ K₁ d₁ _ _ _ {X₁} σ₁ s₁ _ _ _ _ _ _ ih _ _ _ _ _ _ S₂ φ ↦
      CobordantSequence.rec
        (motive := fun _ X₂ _ _ _ _ _ ↦ (X₂ ⟶ X₁) → Prop)
        (fun _ _ ↦ False)
        (fun {m X₂₀ fX₂₀ DX₂₀ act₂₀ t₂₀} S₂₀ K₂ d₂ _ _ _ {_} σ₂ s₂ _ _ _ _ _ _ _ φ ↦
          ∃ φ₀ : X₂₀ ⟶ X₁₀,
            ih m X₂₀ fX₂₀ DX₂₀ act₂₀ t₂₀ S₂₀ φ₀ ∧
            (∀ e : ℤ,
              (weightedSectionIdeal K₁ d₁ e).comap φ₀ = weightedSectionIdeal K₂ d₂ e) ∧
            φ ≫ σ₁ = σ₂ ≫ φ₀ ∧ φ.appTop s₁ = s₂)
        S₂ φ)
    S₁ n₂ X₂ fX₂ DX₂ act₂ t₂ S₂ φ

/-- A sequence `S'` of the same length as `S` which is equal to a reduced pullback `T` of `S`
along a smooth `γ : W ⟶ W`, through `ψ`, is a pullback of `S` along `γ` up to the ideals of
sections, through `ψ ≫ h`. -/
private theorem pullRel_of {k : Type u} [Field k] {B W : Scheme.{u}} {sB : B ⟶ Spec (.of k)}
    {DB : Mori.Divisor B} {f : W ⟶ B} {DW : W.IdealSheafData} {γ : W ⟶ W} [Smooth γ]
    {n : ℕ} {X : Scheme.{u}} {fX : X ⟶ B} {DX : X.IdealSheafData}
    {act : ModObj (torus k n).X (Over.mk (fX ≫ sB))} {s : Fin n → Γ(X, ⊤)}
    {S : CobordantSequence sB DB f DW n X fX DX act s} {l : Fin n → Label}
    {m : ℕ} {Z : Scheme.{u}} {fZ : Z ⟶ B} {DZ : Z.IdealSheafData}
    {actZ : ModObj (torus k m).X (Over.mk (fZ ≫ sB))} {t : Fin m → Γ(Z, ⊤)}
    {T : CobordantSequence sB DB (γ ≫ f) (DW.comap γ).radical m Z fZ DZ actZ t}
    {lT : Fin m → Label} {h : Z ⟶ X}
    (H : CobordantSequence.IsReducedPullback γ S l T lT h) :
    ∀ {n' : ℕ} {X' : Scheme.{u}} {fX' : X' ⟶ B} {DX' : X'.IdealSheafData}
      {act' : ModObj (torus k n').X (Over.mk (fX' ≫ sB))} {t' : Fin n' → Γ(X', ⊤)}
      {S' : CobordantSequence sB DB (γ ≫ f) (DW.comap γ).radical n' X' fX' DX' act' t'}
      {l' : Fin n' → Label} {ψ : X' ⟶ Z},
      n' = n → EqR T lT S' l' ψ → PullRel γ S S' (ψ ≫ h) := by
  induction H with
  | nil hW hY =>
    intro n' X' fX' DX' act' t' S' l' ψ hn hE
    cases S' with
    | nil hY' =>
      have e : ψ = 𝟙 _ := hE
      subst e
      show 𝟙 _ ≫ γ = γ
      exact Category.id_comp _
    | snoc => exact hE.elim
  | @keep n₁ X₁ fX₁ DX₁ act₁ s₀₁ S₁ l₁ m₁ Z₁ fZ₁ DZ₁ actZ₁ t₀₁ A₁ lA₁ h₁ K₁ d₁ hK₁ cK₁ cJ₁
      X₁' σ₁ s₁ act₁' hCB₁ hσ₁ hs₁ hX₁ hact₁ hK₁' cK₁' cJ₁' Z₁' σ₁' s₁' actZ₁' hCB₁' hσ₁'
      hs₁' hZ₁ hactZ₁ H₁ hne₁ μ₁ h₁' comp₁ app₁ ih =>
    intro n' X' fX' DX' act' t' S' l' ψ hn hE
    cases S' with
    | nil => exact hE.elim
    | snoc S'₀ K' d' hK' cK' cJ' σ'' s'' act'' hCB'' hσ'' hs'' hX'' hact'' =>
      obtain ⟨-, φ₀, hφ₀, hJ, -, hσφ, hsφ⟩ := hE
      rw [Fin.init_snoc] at hφ₀
      refine ⟨φ₀ ≫ h₁, ih (by omega) hφ₀, fun e => ?_, ?_, ?_⟩
      · rw [Scheme.IdealSheafData.comap_comp,
          ← (H₁.weightedSectionIdeal_comap K₁ hK₁.pos cK₁ cJ₁).1 e]
        exact hJ e
      · rw [Category.assoc, comp₁, ← Category.assoc, hσφ, Category.assoc]
      · rw [Scheme.Hom.comp_appTop, CommRingCat.comp_apply, app₁, hsφ]
  | @delete n₁ X₁ fX₁ DX₁ act₁ s₀₁ S₁ l₁ m₁ Z₁ fZ₁ DZ₁ actZ₁ t₀₁ A₁ lA₁ h₁ K₁ d₁ hK₁ cK₁ cJ₁
      X₁' σ₁ s₁ act₁' hCB₁ hσ₁ hs₁ hX₁ hact₁ H₁ htop₁ μ₁ h₁' comp₁ app₁ ih =>
    intro n' X' fX' DX' act' t' S' l' ψ hn hE
    exfalso
    have h1 := (CobordantSequence.comp_eq_of_equalThrough A₁ lA₁ S' l' ψ hE).1
    have h2 := IsReducedPullback_length_le H₁
    omega

/-- Commutation of a lift `φ` of an automorphism, fixing `s`, with the lifted action. -/
private lemma comm_aux {k : Type u} [Field k] {W W' : Scheme.{u}} {p : W ⟶ Spec (.of k)}
    {K : W.IdealSheafData} {d : ℕ} {σ : W' ⟶ W} {s : Γ(W', ⊤)}
    [ModObj ((Spec (.of k[T;T⁻¹])).asOver (Spec (.of k))) (Over.mk (σ ≫ p))]
    (hσ : IsCobordantBlowup p K d σ s)
    {T₁ M : Over (Spec (.of k))} (c : Γ(M.left, ⊤)) (hc : IsUnit c)
    (a : (T₁ ⊗ M) ⊗ Over.mk (σ ≫ p) ⟶ Over.mk (σ ≫ p)) (a₁ : T₁ ⊗ Over.mk p ⟶ Over.mk p)
    (hσa : a.left ≫ σ = ((fst T₁ M ⊗ₘ Over.homMk σ rfl) ≫ a₁).left)
    (has : a.left.appTop s = (fst (T₁ ⊗ M) (Over.mk (σ ≫ p)) ≫ snd T₁ M).left.appTop c *
      (snd (T₁ ⊗ M) (Over.mk (σ ≫ p))).left.appTop s)
    (φ : Over.mk (σ ≫ p) ⟶ Over.mk (σ ≫ p)) (φ₀ : Over.mk p ⟶ Over.mk p)
    (hφσ : φ.left ≫ σ = σ ≫ φ₀.left) (hφs : φ.left.appTop s = s)
    (hφ₀ : a₁ ≫ φ₀ = (T₁ ◁ φ₀) ≫ a₁) : a ≫ φ = ((T₁ ⊗ M) ◁ φ) ≫ a := by
  have hφ : φ ≫ (Over.homMk σ rfl : Over.mk (σ ≫ p) ⟶ Over.mk p) =
      (Over.homMk σ rfl : Over.mk (σ ≫ p) ⟶ Over.mk p) ≫ φ₀ := by
    ext; simpa using hφσ
  have E : ((T₁ ⊗ M) ◁ φ) ≫ (fst T₁ M ⊗ₘ (Over.homMk σ rfl : Over.mk (σ ≫ p) ⟶ Over.mk p)) =
      (fst T₁ M ⊗ₘ (Over.homMk σ rfl : Over.mk (σ ≫ p) ⟶ Over.mk p)) ≫ (T₁ ◁ φ₀) := by
    rw [← id_tensorHom, ← id_tensorHom, tensorHom_comp_tensorHom, tensorHom_comp_tensorHom, hφ]
    simp
  have key : (fst T₁ M ⊗ₘ (Over.homMk σ rfl : Over.mk (σ ≫ p) ⟶ Over.mk p)) ≫ a₁ ≫ φ₀ =
      ((T₁ ⊗ M) ◁ φ) ≫ (fst T₁ M ⊗ₘ (Over.homMk σ rfl : Over.mk (σ ≫ p) ⟶ Over.mk p)) ≫ a₁ := by
    rw [hφ₀, ← Category.assoc, ← Category.assoc, E]
  have key' := congrArg Over.Hom.left key
  simp only [Over.comp_left] at key'
  have hfl : Flat (snd (T₁ ⊗ M) (Over.mk (σ ≫ p))).left := by
    rw [Over.snd_left]
    haveI : Flat (T₁ ⊗ M).hom := inferInstance
    infer_instance
  have hχ : ((T₁ ⊗ M) ◁ φ).left.appTop ((fst (T₁ ⊗ M) (Over.mk (σ ≫ p)) ≫ snd T₁ M).left.appTop
      c) = (fst (T₁ ⊗ M) (Over.mk (σ ≫ p)) ≫ snd T₁ M).left.appTop c := by
    rw [← comp_appTop_apply, ← Over.comp_left, ← Category.assoc, whiskerLeft_fst]
  have hpr : ((T₁ ⊗ M) ◁ φ).left.appTop ((snd (T₁ ⊗ M) (Over.mk (σ ≫ p))).left.appTop s) =
      (snd (T₁ ⊗ M) (Over.mk (σ ≫ p))).left.appTop s := by
    rw [← comp_appTop_apply, ← Over.comp_left, whiskerLeft_snd, Over.comp_left,
      comp_appTop_apply, hφs]
  apply Over.OverMorphism.ext
  rw [Over.comp_left, Over.comp_left]
  refine hσ.hom_ext_of_nzd _ _ ?_ ?_ ?_
  · rw [Category.assoc, hφσ, ← Category.assoc, hσa, Category.assoc, hσa, ← Over.comp_left,
      ← Over.comp_left]
    exact congrArg Over.Hom.left key
  · rw [comp_appTop_apply, comp_appTop_apply, hφs, has, map_mul, hχ, hpr]
  · intro V t ht
    rw [comp_appTop_apply, hφs, has, map_mul] at ht
    have hu : IsUnit (((T₁ ⊗ M) ⊗ Over.mk (σ ≫ p)).left.presheaf.map (homOfLE (le_top : V ≤ ⊤)).op
        ((fst (T₁ ⊗ M) (Over.mk (σ ≫ p)) ≫ snd T₁ M).left.appTop c)) :=
      (hc.map (fst (T₁ ⊗ M) (Over.mk (σ ≫ p)) ≫ snd T₁ M).left.appTop.hom).map
        (((T₁ ⊗ M) ⊗ Over.mk (σ ≫ p)).left.presheaf.map (homOfLE (le_top : V ≤ ⊤)).op).hom
    rw [mul_assoc, hu.mul_right_eq_zero] at ht
    haveI := hfl
    exact sReg_of_flat (snd (T₁ ⊗ M) (Over.mk (σ ≫ p))).left s hσ.sReg V t ht

/-- A family of endomorphisms indexed by a group, compatible with products and with the unit,
is a group homomorphism to the automorphism group. -/
private def autOfFamily {C : Type*} [Category C] {G : Type*} [Group G] {X : C}
    (h : G → (X ⟶ X)) (h1 : h 1 = 𝟙 X) (hmul : ∀ g g', h (g * g') = h g' ≫ h g) : G →* Aut X where
  toFun g := Aut.of
    { hom := h g
      inv := h g⁻¹
      hom_inv_id := by rw [← hmul, inv_mul_cancel, h1]
      inv_hom_id := by rw [← hmul, mul_inv_cancel, h1] }
  map_one' := by
    apply Aut.ext
    exact Iso.ext (by simpa using h1)
  map_mul' g g' := by
    apply Aut.ext
    exact Iso.ext (hmul g g')

/-- An endomorphism over `B` as an endomorphism in `Over (Spec k)`. -/
private noncomputable def liftOver {k : Type u} [Field k] {B : Scheme.{u}} (sB : B ⟶ Spec (.of k))
    {X : Scheme.{u}} {fX : X ⟶ B} (h : X ⟶ X) (w : h ≫ fX = fX) :
    Over.mk (fX ≫ sB) ⟶ Over.mk (fX ≫ sB) :=
  Over.homMk h (by dsimp; rw [← Category.assoc, w])

/-- The stage invariants of an endomorphism `h` of a stage `X`: it lies over `B`, preserves the
boundary and commutes with the torus action. -/
private def StageInv {k : Type u} [Field k] {B : Scheme.{u}} (sB : B ⟶ Spec (.of k)) {n : ℕ}
    {X : Scheme.{u}} (fX : X ⟶ B) (DX : X.IdealSheafData)
    (act : ModObj (torus k n).X (Over.mk (fX ≫ sB))) (h : X ⟶ X) : Prop :=
  h ≫ fX = fX ∧ DX.comap h = DX ∧
    ∃ φ : Over.mk (fX ≫ sB) ⟶ Over.mk (fX ≫ sB), φ.left = h ∧
      act.smul ≫ φ = ((torus k n).X ◁ φ) ≫ act.smul

/-- The conclusion of the theorem along the recursor of `CobordantSequence`. -/
private def InvProp {k : Type u} [Field k] {B W : Scheme.{u}} {sB : B ⟶ Spec (.of k)}
    {DB : Mori.Divisor B} {f : W ⟶ B} {DW : W.IdealSheafData} {G : Type v} [Group G]
    (ρ : G →* Aut W) {n : ℕ} {X : Scheme.{u}} {fX : X ⟶ B} {DX : X.IdealSheafData}
    {act : ModObj (torus k n).X (Over.mk (fX ≫ sB))} {s : Fin n → Γ(X, ⊤)}
    (S : CobordantSequence sB DB f DW n X fX DX act s) (Φ : G →* Aut X) : Prop :=
  CobordantSequence.rec
        (motive := fun _ X₁ _ _ _ _ _ ↦ (G →* Aut X₁) → Prop)
        (fun _ Φ₀ ↦ Φ₀ = ρ)
        (fun {n₁ X₁ fX₁ DX₁ _ _} _ K d _ _ _ {X₂} σ s₂ act₂ _ _ _ _ _ ih Φ₂ ↦
          ∃ Φ₁ : G →* Aut X₁, ih Φ₁ ∧ ∀ g : G,
            (∀ e : ℤ, (weightedSectionIdeal K d e).comap (Φ₁ g).asIso.hom =
              weightedSectionIdeal K d e) ∧
            (Φ₂ g).asIso.hom ≫ σ = σ ≫ (Φ₁ g).asIso.hom ∧
            (Φ₂ g).asIso.hom.appTop s₂ = s₂ ∧
            (DX₁.comap σ ⊓ Scheme.IdealSheafData.ofIdealTop (Ideal.span {s₂})).radical.comap
                (Φ₂ g).asIso.hom =
              (DX₁.comap σ ⊓ Scheme.IdealSheafData.ofIdealTop (Ideal.span {s₂})).radical ∧
            ∃ φ : Over.mk ((σ ≫ fX₁) ≫ sB) ⟶ Over.mk ((σ ≫ fX₁) ≫ sB),
              φ.left = (Φ₂ g).asIso.hom ∧
                act₂.smul ≫ φ =
                  ((Nat.rec (motive := fun _ ↦ Mon (Over (Spec (.of k)))) (𝟙_ _)
                    (fun _ G ↦ G ⊗ Mon.mk ((Spec (.of k[T;T⁻¹])).asOver (Spec (.of k))))
                    (n₁ + 1)).X ◁ φ) ≫ act₂.smul)
        S Φ

/-- The lifting of the group action, stage by stage, given pullbacks up to the ideals of sections
of the sequence onto itself along the automorphisms. -/
private theorem claim {k : Type u} [Field k] {B W : Scheme.{u}} {sB : B ⟶ Spec (.of k)}
    {DB : Mori.Divisor B} {f : W ⟶ B} {DW : W.IdealSheafData} {G : Type v} [Group G]
    (ρ : G →* Aut W) (hρB : ∀ g, (ρ g).asIso.hom ≫ f = f)
    (hρD : ∀ g, DW.comap (ρ g).asIso.hom = DW)
    {n : ℕ} {X : Scheme.{u}} {fX : X ⟶ B} {DX : X.IdealSheafData}
    {act : ModObj (torus k n).X (Over.mk (fX ≫ sB))} {s : Fin n → Γ(X, ⊤)}
    (S : CobordantSequence sB DB f DW n X fX DX act s) (h : G → (X ⟶ X))
    (H : ∀ g, PullRel (ρ g).asIso.hom S S (h g)) :
    ∃ Φ : G →* Aut X, (∀ g, (Φ g).asIso.hom = h g) ∧ InvProp ρ S Φ ∧
      ∀ g, StageInv sB fX DX act (h g) := by
  induction S with
  | nil hW =>
    have hh : ∀ g, h g = (ρ g).asIso.hom := fun g => H g
    refine ⟨ρ, fun g => (hh g).symm, rfl, fun g => ?_⟩
    rw [hh g]
    refine ⟨hρB g, hρD g, liftOver sB (ρ g).asIso.hom (hρB g), rfl, ?_⟩
    exact (leftUnitor_naturality (liftOver sB (ρ g).asIso.hom (hρB g))).symm
  | @snoc n X fX DX act s₀ S K d hK comap_K comap_wSI X' σ s act' isCB smul_comp smul_s hX' hact'
      ih =>
    have hinv : ∀ g, ∃ h₀ : X ⟶ X, PullRel (ρ g).asIso.hom S S h₀ ∧
        (∀ e : ℤ, (weightedSectionIdeal K d e).comap h₀ = weightedSectionIdeal K d e) ∧
        h g ≫ σ = σ ≫ h₀ ∧ (h g).appTop s = s := fun g => H g
    choose h₀ H₀ hJ₀ hσ hs using hinv
    obtain ⟨Φ₁, hΦ₁, hrec₁, hinv₁⟩ := ih h₀ H₀
    obtain ⟨inst, hsm, hσB⟩ := isCB
    have hd : 0 < d := hK.pos
    have uniq : ∀ u v : X' ⟶ X', u ≫ σ = v ≫ σ → u.appTop s = s → v.appTop s = s → u = v := by
      intro u v h1 hu hv
      refine hσB.hom_ext_of_nzd u v h1 (hu.trans hv.symm) ?_
      intro V t ht
      rw [hu] at ht
      exact hσB.sReg V t ht
    have h₀_one : h₀ 1 = 𝟙 X := by rw [← hΦ₁ 1, map_one]; rfl
    have h₀_mul : ∀ g g', h₀ (g * g') = h₀ g' ≫ h₀ g := by
      intro g g'
      rw [← hΦ₁, ← hΦ₁, ← hΦ₁, map_mul]; rfl
    have e_one : h 1 = 𝟙 X' :=
      uniq _ _ (by rw [hσ, h₀_one, Category.comp_id, Category.id_comp]) (hs 1) (by simp)
    have e_mul : ∀ g g', h (g * g') = h g' ≫ h g := fun g g' =>
      uniq _ _ (by rw [hσ, h₀_mul, Category.assoc, hσ, ← Category.assoc (h g'), hσ,
        Category.assoc]) (hs _) (by rw [comp_appTop_apply, hs, hs])
    have hfX' : ∀ g, h g ≫ σ ≫ fX = σ ≫ fX := fun g => by
      rw [← Category.assoc, hσ g, Category.assoc, (hinv₁ g).1]
    have hbd : ∀ g, ((DX.comap σ ⊓ Scheme.IdealSheafData.ofIdealTop
        (Ideal.span {s})).radical).comap (h g) = (DX.comap σ ⊓
          Scheme.IdealSheafData.ofIdealTop (Ideal.span {s})).radical := by
      intro g
      set R := (DX.comap σ ⊓ Scheme.IdealSheafData.ofIdealTop (Ideal.span {s})).radical with hR
      refine le_antisymm
        (boundary_comap_le DX σ s (h₀ g) (h g) (hinv₁ g).2.1 (hσ g) (hs g)) ?_
      have le2 := boundary_comap_le DX σ s (h₀ g⁻¹) (h g⁻¹) (hinv₁ g⁻¹).2.1 (hσ g⁻¹) (hs g⁻¹)
      have e : h g ≫ h g⁻¹ = 𝟙 X' := by rw [← e_mul, inv_mul_cancel, e_one]
      calc R = R.comap (𝟙 X') := (Scheme.IdealSheafData.comap_id _).symm
        _ = R.comap (h g ≫ h g⁻¹) := by rw [e]
        _ = (R.comap (h g⁻¹)).comap (h g) := Scheme.IdealSheafData.comap_comp _ _ _
        _ ≤ R.comap (h g) := Scheme.IdealSheafData.comap_mono _ le2
    have hc : IsUnit ((Scheme.ΓSpecIso (.of k[T;T⁻¹])).inv (T (-1))) :=
      (LaurentPolynomial.isUnit_T (-1)).map (Scheme.ΓSpecIso (.of k[T;T⁻¹])).inv.hom
    have hcomm : ∀ g, ∃ φ : Over.mk ((σ ≫ fX) ≫ sB) ⟶ Over.mk ((σ ≫ fX) ≫ sB),
        φ.left = h g ∧ act'.smul ≫ φ = ((torus k (n + 1)).X ◁ φ) ≫ act'.smul := by
      intro g
      obtain ⟨_, _, φ₀, hφ₀l, hφ₀c⟩ := hinv₁ g
      refine ⟨liftOver sB (h g) (hfX' g), rfl, ?_⟩
      exact comm_aux (p := fX ≫ sB) (T₁ := (torus k n).X)
        (M := (Spec (.of k[T;T⁻¹])).asOver (Spec (.of k))) hσB _ hc act'.smul act.smul
        smul_comp smul_s (liftOver sB (h g) (hfX' g)) φ₀ (by rw [hφ₀l]; exact hσ g) (hs g) hφ₀c
    refine ⟨autOfFamily h e_one e_mul, fun _ => rfl, ?_, fun g => ?_⟩
    · show ∃ Φ₁' : G →* Aut X, InvProp ρ S Φ₁' ∧ ∀ g : G, _
      refine ⟨Φ₁, hrec₁, fun g => ⟨fun e => ?_, hσ g |>.trans (by rw [hΦ₁ g]), hs g, hbd g,
        hcomm g⟩⟩
      rw [hΦ₁ g]
      exact hJ₀ g e
    · exact ⟨hfX' g, hbd g, hcomm g⟩

/-- The type of the values of an order reduction functor. -/
private abbrev RedValue (k : Type u) [Field k] {B W : Scheme.{u}} (sB : B ⟶ Spec (.of k))
    (DB : Mori.Divisor B) (f : W ⟶ B) (DW : W.IdealSheafData) : Type (u + 1) :=
  Option (Σ (m : ℕ) (X : Scheme.{u}) (fX : X ⟶ B) (DX : X.IdealSheafData)
    (act : ModObj (torus k m).X (Over.mk (fX ≫ sB))) (s : Fin m → Γ(X, ⊤)),
    {p : CobordantSequence sB DB f DW m X fX DX act s × (Fin m → Label) //
      p.1.IsLabelling p.2})

/-- Transport of the value of an order reduction functor along the identifications of the data of
a test morphism which is an automorphism. -/
private theorem diag_aux {k : Type u} [Field k]
    {F : ∀ {B W : Scheme.{u}} (sB : B ⟶ Spec (.of k)) (DB : Mori.Divisor B) (f : W ⟶ B)
      (DW : W.IdealSheafData), MarkedIdeal W → RedValue k sB DB f DW}
    {B W : Scheme.{u}} {sB : B ⟶ Spec (.of k)} {DB : Mori.Divisor B} {f f' : W ⟶ B}
    {DW DW' : W.IdealSheafData} (hf : f' = f) (hD : DW' = DW) (𝔞 : MarkedIdeal W) {g : W ⟶ W}
    (hI : 𝔞.I.comap g = 𝔞.I)
    {n : ℕ} {X : Scheme.{u}} {fX : X ⟶ B} {DX : X.IdealSheafData}
    {act : ModObj (torus k n).X (Over.mk (fX ≫ sB))} {s : Fin n → Γ(X, ⊤)}
    {S : CobordantSequence sB DB f DW n X fX DX act s} {l : Fin n → Label}
    {hl : S.IsLabelling l}
    (heq : F sB DB f DW 𝔞 = some ⟨n, X, fX, DX, act, s, ⟨(S, l), hl⟩⟩)
    {m' : ℕ} {Z : Scheme.{u}} {fZ : Z ⟶ B} {DZ : Z.IdealSheafData}
    {actZ : ModObj (torus k m').X (Over.mk (fZ ≫ sB))} {t : Fin m' → Γ(Z, ⊤)}
    {S' : CobordantSequence sB DB f' DW' m' Z fZ DZ actZ t} {l' : Fin m' → Label}
    {hl' : S'.IsLabelling l'}
    (hv : F sB DB f' DW' ⟨𝔞.I.comap g, 𝔞.m⟩ = some ⟨m', Z, fZ, DZ, actZ, t, ⟨(S', l'), hl'⟩⟩) :
    m' = n ∧ ∀ φ : Z ⟶ X, PullRel g S S' φ →
      ∃ h : X ⟶ X, PullRel (f' := f) (DW' := DW) g S S h := by
  subst hf hD
  obtain ⟨I, mm⟩ := 𝔞
  simp only at hI hv
  rw [hI, heq] at hv
  cases hv
  exact ⟨rfl, fun φ hφ => ⟨φ, hφ⟩⟩

/-- **Order reductions are invariant under automorphisms.** Let `F` be an order reduction functor
on `𝒞_n` (or `𝒞_n^max`), `(W, D_W, f)` a log smooth `B`-scheme over the SNC base `(B, D_B)` all of
whose toroidal charts have relative logarithmic dimension `≤ n`, `𝔞 = (ℐ, a)` a marked ideal on
`W` with `a ≥ 1` (of maximal order for `𝒞_n^max`) such that `F(W, ℐ, a)` is the labelled sequence
`(S, l)`, and `ρ : G →* Aut W` an action of a group `G` by automorphisms over `B` preserving `D_W`
and `ℐ`. Then the action lifts to actions `Φ_i : G →* Aut W_i` on all stages of `S`: `Φ_0 = ρ`,
and at each step `σ_{i+1} : W_{i+1} ⟶ W_i` with centre `K_i^{1/d_i}` and exceptional coordinate
`s`, every `J_e(K_i, d_i)` is `Φ_i`-stable, `Φ_{i+1} g` lies over `Φ_i g` and fixes `s` (so it is
`f s^{-e} ↦ (Φ_i g)^*(f) s^{-e}`), preserves `D_{W_{i+1}}` and commutes with the action of
`T_{i+1}`. -/
@[mmp "lem_tzn1_lg_invariant_sequence"]
public theorem IsLogOrderReductionFunctor.exists_monoidHom_aut_of_eq_some {k : Type u} [Field k]
    {n : ℤ} {maxOrder : Bool}
    {F : ∀ {B W : Scheme.{u}} (sB : B ⟶ Spec (.of k)) (DB : Mori.Divisor B) (f : W ⟶ B)
      (DW : W.IdealSheafData), MarkedIdeal W →
      Option (Σ (m : ℕ) (X : Scheme.{u}) (fX : X ⟶ B) (DX : X.IdealSheafData)
        (act : ModObj (Nat.rec (motive := fun _ ↦ Mon (Over (Spec (.of k)))) (𝟙_ _)
          (fun _ G ↦ G ⊗ Mon.mk ((Spec (.of k[T;T⁻¹])).asOver (Spec (.of k)))) m).X
          (Over.mk (fX ≫ sB)))
        (s : Fin m → Γ(X, ⊤)),
        {p : CobordantSequence sB DB f DW m X fX DX act s × (Fin m → Label) //
          p.1.IsLabelling p.2})}
    (hF : IsLogOrderReductionFunctor k n maxOrder F)
    -- `(W, ℐ, a) ∈ 𝒞`
    {B W : Scheme.{u}} {sB : B ⟶ Spec (.of k)} {DB : Mori.Divisor B} {f : W ⟶ B}
    {DW : W.IdealSheafData} (hB : IsSNCBase sB DB) (hW : IsLogSmoothOver sB DB f DW)
    (hWn : ∀ (w : W) (c : ToroidalChartOverBase sB DB f DW w), (c.relativeLogDimension : ℤ) ≤ n)
    (𝔞 : MarkedIdeal W) (h𝔞 : 1 ≤ 𝔞.m) (hmax : maxOrder = true → 𝔞.HasMaximalLogOrder f DW)
    -- `F(W, ℐ, a) = (S, l)`
    {m : ℕ} {X : Scheme.{u}} {fX : X ⟶ B} {DX : X.IdealSheafData}
    {act : ModObj (Nat.rec (motive := fun _ ↦ Mon (Over (Spec (.of k)))) (𝟙_ _)
      (fun _ G ↦ G ⊗ Mon.mk ((Spec (.of k[T;T⁻¹])).asOver (Spec (.of k)))) m).X
      (Over.mk (fX ≫ sB))}
    {s : Fin m → Γ(X, ⊤)} {S : CobordantSequence sB DB f DW m X fX DX act s}
    {l : Fin m → Label} {hl : S.IsLabelling l}
    (heq : F sB DB f DW 𝔞 = some ⟨m, X, fX, DX, act, s, ⟨(S, l), hl⟩⟩)
    -- the action of `G` on `W` over `B`, preserving `D_W` and `ℐ`
    {G : Type v} [Group G] (ρ : G →* Aut W) (hρB : ∀ g, (ρ g).asIso.hom ≫ f = f)
    (hρD : ∀ g, DW.comap (ρ g).asIso.hom = DW) (hρI : ∀ g, 𝔞.I.comap (ρ g).asIso.hom = 𝔞.I) :
    ∃ Φ : G →* Aut X,
      CobordantSequence.rec
        (motive := fun _ X₁ _ _ _ _ _ ↦ (G →* Aut X₁) → Prop)
        (fun _ Φ₀ ↦ Φ₀ = ρ)
        (fun {n₁ X₁ fX₁ DX₁ _ _} _ K d _ _ _ {X₂} σ s₂ act₂ _ _ _ _ _ ih Φ₂ ↦
          ∃ Φ₁ : G →* Aut X₁, ih Φ₁ ∧ ∀ g : G,
            (∀ e : ℤ, (weightedSectionIdeal K d e).comap (Φ₁ g).asIso.hom =
              weightedSectionIdeal K d e) ∧
            (Φ₂ g).asIso.hom ≫ σ = σ ≫ (Φ₁ g).asIso.hom ∧
            (Φ₂ g).asIso.hom.appTop s₂ = s₂ ∧
            (DX₁.comap σ ⊓ Scheme.IdealSheafData.ofIdealTop (Ideal.span {s₂})).radical.comap
                (Φ₂ g).asIso.hom =
              (DX₁.comap σ ⊓ Scheme.IdealSheafData.ofIdealTop (Ideal.span {s₂})).radical ∧
            ∃ φ : Over.mk ((σ ≫ fX₁) ≫ sB) ⟶ Over.mk ((σ ≫ fX₁) ≫ sB),
              φ.left = (Φ₂ g).asIso.hom ∧
                act₂.smul ≫ φ =
                  ((Nat.rec (motive := fun _ ↦ Mon (Over (Spec (.of k)))) (𝟙_ _)
                    (fun _ G ↦ G ⊗ Mon.mk ((Spec (.of k[T;T⁻¹])).asOver (Spec (.of k))))
                    (n₁ + 1)).X ◁ φ) ≫ act₂.smul)
        S Φ := by
  obtain ⟨-, -, hOR2, -⟩ := hF
  have hDW : DW.radical = DW := by
    haveI := hW.isReduced
    rw [← Scheme.IdealSheafData.vanishingIdeal_support]
    exact (Scheme.IdealSheafData.eq_vanishingIdeal_of_isReduced_subscheme _ _ rfl).symm
  have hdiag : ∀ g : G, ∃ h : X ⟶ X, PullRel (f' := f) (DW' := DW) (ρ g).asIso.hom S S h := by
    intro g
    haveI : Smooth (ρ g).asIso.hom := inferInstance
    have hDW' : (DW.comap (ρ g).asIso.hom).radical = DW := by rw [hρD g]; exact hDW
    obtain ⟨mT, ZT, fZT, DZT, actT, tT, T, lT, hT, hRP, m', Z, fZ, DZ, actZ, t, S', l', hl', ψ,
      hv, hE⟩ := hOR2 sB DB f DW 𝔞 ⟨hB, hW, hWn, h𝔞, hmax⟩ sB DB ((ρ g).asIso.hom ≫ f)
      (DW.comap (ρ g).asIso.hom).radical (ρ g).asIso.hom (IsTestMorphism.of_smooth _)
      (by rw [hρB g, hDW', hρI g]; exact ⟨hB, hW, hWn, h𝔞, hmax⟩) S l hl heq
    obtain ⟨hlen, hfin⟩ := diag_aux (F := F) (hρB g) hDW' 𝔞 (hρI g) heq hv
    exact hfin _ (pullRel_of hRP hlen hE)
  choose h H using hdiag
  obtain ⟨Φ, -, hrec, -⟩ := claim ρ hρB hρD S h H
  exact ⟨Φ, hrec⟩

end MMP

end
