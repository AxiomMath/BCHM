module
public import Mathlib
public import MMP.Attr
public import MMP.AlgebraicGeometry.Toroidal.CobordantBlowup.BaseChange.ReesChartVertex
public import MMP.AlgebraicGeometry.Toroidal.CobordantBlowup.Centre.ReesAlgebraFiniteType
public import MMP.AlgebraicGeometry.Toroidal.CobordantBlowup.Centre.ReesAlgebraIntegralClosure

/-!
# Finiteness of the chart homomorphism of the Rees model of a base change

Let `g : W'' ⟶ W` be a morphism of schemes, `K` an ideal sheaf on `W` and `d ≥ 1`, and let
`U ⊆ W`, `U'' ⊆ g⁻¹(U)` be affine opens, with `R = Γ(W, U)` and `R'' = Γ(W'', U'')`. Let
`A = A(K^{1/d})(U)` and `A'' = A((K 𝒪_{W''})^{1/d})(U'')` be the Rees algebras
(`weightedReesAlgebra`), and `φ : R'' ⊗_R A → A''`, `r ⊗ a ↦ r · g^*(a)`, the chart homomorphism
of `exists_algHom_tensorProduct_weightedReesAlgebra`.

If `(K 𝒪_{W''}, d)` is a centre on a log smooth `B''`-scheme `W''` over an SNC base, then `A''` is
a finite `R'' ⊗_R A`-module through `φ`. Indeed `A''` is the integral closure of
`R''[s, K R'' s^{-d}]` in `R''[s, s⁻¹]` (`integralClosure_adjoin_eq_weightedReesAlgebra`), and
`R''[s, K R'' s^{-d}]` lies in the image of `φ`; so `A''` is integral over `R'' ⊗_R A`. It is a
finitely generated `R''`-algebra (`IsToroidalCentre.exists_fg_subalgebra_eq_weightedReesAlgebra`),
hence a finitely generated `R'' ⊗_R A`-algebra, and so a finite one.

## Main results

* `IsToroidalCentre.finite_algHom_tensorProduct_weightedReesAlgebra`: every `R''`-algebra
  homomorphism `φ : R'' ⊗_R A(K^{1/d})(U) → A((K 𝒪_{W''})^{1/d})(U'')` given on pure tensors by
  `r ⊗ a ↦ r · g^*(a)` is finite.

## Implementation notes

* The encoding of `R`, `R''`, `A`, `A''`, of the `R`-algebra structure of `R''` and of the formula
  for `φ` is that of `exists_algHom_tensorProduct_weightedReesAlgebra`, whose homomorphism
  satisfies the hypothesis on `φ`. Since that formula determines `φ`, the statement is made for
  every `φ` satisfying it.
* Włodarczyk states the result for the base change `g : W'' ⟶ W` of a log smooth `B`-scheme
  along a base modification and a centre `(K, d)` on `W`. Only the conclusions drawn from that
  setting are needed: `B''` is an SNC base, `W''` is log smooth over it and `(K 𝒪_{W''}, d)` is a
  centre on `W''` (`IsToroidalCentre.comap_of_isNormalizedBaseChange`); `g` is otherwise
  arbitrary.

## References

* [J. Włodarczyk, *Functorial resolution except for toroidal locus. Toroidal compactification*]
-/

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry LaurentPolynomial TensorProduct

universe u

namespace MMP

private lemma map_T {R R' : Type*} [CommRing R] [CommRing R'] (f : R →+* R') (n : ℤ) :
    AddMonoidAlgebra.mapRingHom ℤ f (T n : R[T;T⁻¹]) = T n := by
  have : (T n : R[T;T⁻¹]) = C 1 * T n := by simp
  rw [this, ← single_eq_C_mul_T]
  erw [AddMonoidAlgebra.mapRingHom_single]
  simp [← single_eq_C_mul_T]
  rfl

private lemma map_C_mul_T {R R' : Type*} [CommRing R] [CommRing R'] (f : R →+* R') (n : ℤ)
    (a : R) :
    AddMonoidAlgebra.mapRingHom ℤ f (C a * T n : R[T;T⁻¹]) = C (f a) * T n := by
  rw [← single_eq_C_mul_T, ← single_eq_C_mul_T]
  erw [AddMonoidAlgebra.mapRingHom_single]

private lemma isIntegralElem_of_isIntegral_subalgebra {R S L : Type*} [CommRing R] [CommRing S]
    [CommRing L] [Algebra R L] (π : S →+* L) (B : Subalgebra R L)
    (hB : ∀ b ∈ B, b ∈ π.range) {x : L} (hx : IsIntegral B x) : π.IsIntegralElem x := by
  obtain ⟨p, hp, hpx⟩ := hx
  let ι : B →+* π.range := (algebraMap B L).codRestrict π.range (fun b => hB b b.2)
  have hcomp : π.range.subtype.comp ι = algebraMap B L := rfl
  have hmon : (p.map ι).Monic := hp.map ι
  have hev : Polynomial.eval₂ π.range.subtype x (p.map ι) = 0 := by
    rw [Polynomial.eval₂_map, hcomp]; exact hpx
  obtain ⟨q0, hq0⟩ := Polynomial.map_surjective π.rangeRestrict
    (RingHom.rangeRestrict_surjective π) (p.map ι)
  obtain ⟨q, hqm, -, hqmon⟩ := Polynomial.lifts_and_natDegree_eq_and_monic
    (f := π.rangeRestrict) (p := p.map ι) ⟨q0, hq0⟩ hmon
  refine ⟨q, hqmon, ?_⟩
  have : Polynomial.eval₂ π x q = Polynomial.eval₂ π.range.subtype x (q.map π.rangeRestrict) := by
    rw [Polynomial.eval₂_map]; rfl
  rw [this, hqm]; exact hev

private lemma mem_weightedReesAlgebra_of_mem_gens {X : Scheme.{u}} (K : X.IdealSheafData)
    {d : ℕ} (hd : 0 < d) (U : X.affineOpens) {s : Γ(X, U)[T;T⁻¹]}
    (hs : s ∈ insert (T 1) ((fun k ↦ C k * T (-(d : ℤ))) '' (K.ideal U : Set Γ(X, U)))) :
    s ∈ weightedReesAlgebra K d U := by
  have h1 : s ∈ ((integralClosure
        (Algebra.adjoin Γ(X, U)
          (insert (T 1) ((fun k ↦ C k * T (-(d : ℤ))) '' (K.ideal U : Set Γ(X, U)))))
        Γ(X, U)[T;T⁻¹] : Subalgebra _ Γ(X, U)[T;T⁻¹]) : Set Γ(X, U)[T;T⁻¹]) := by
    rw [SetLike.mem_coe, mem_integralClosure_iff]
    exact isIntegral_algebraMap
      (x := (⟨s, Algebra.subset_adjoin hs⟩ : Algebra.adjoin Γ(X, U)
        (insert (T 1) ((fun k ↦ C k * T (-(d : ℤ))) '' (K.ideal U : Set Γ(X, U))))))
  rw [integralClosure_adjoin_eq_weightedReesAlgebra K hd U] at h1
  exact h1

/-- **The chart homomorphism of the Rees model is finite.** Let `g : W'' ⟶ W`, `K` an ideal sheaf
on `W`, `U ⊆ W`, `U'' ⊆ g⁻¹(U)` affine opens, `R = Γ(W, U)`, `R'' = Γ(W'', U'')`,
`A = A(K^{1/d})(U)` and `A'' = A((K 𝒪_{W''})^{1/d})(U'')`. If `(K 𝒪_{W''}, d)` is a centre on a log
smooth `B''`-scheme `W''` over an SNC base `B''`, then every homomorphism of `R''`-algebras
`φ : R'' ⊗_R A → A''` with `φ(r ⊗ a) = r · g^*(a)` is finite. -/
@[mmp "lem_tzn1_cb_blowup_base_change_rees_model_chart_finite"]
public theorem IsToroidalCentre.finite_algHom_tensorProduct_weightedReesAlgebra {k : Type u}
    [Field k] {B'' W W'' : Scheme.{u}} {sB'' : B'' ⟶ Spec (.of k)} {D'' : Mori.Divisor B''}
    {f'' : W'' ⟶ B''} {DW'' : W''.IdealSheafData} {g : W'' ⟶ W} {K : W.IdealSheafData} {d : ℕ}
    (hK'' : IsToroidalCentre sB'' D'' f'' DW'' (K.comap g) d) (hB'' : IsSNCBase sB'' D'')
    (hW'' : IsLogSmoothOver sB'' D'' f'' DW'') (U : W.affineOpens) (U'' : W''.affineOpens)
    (hU : U''.1 ≤ g ⁻¹ᵁ U.1) :
    letI : Algebra Γ(W, U) Γ(W'', U'') := (g.appLE U.1 U''.1 hU).hom.toAlgebra
    let A := Algebra.adjoin Γ(W, U) (weightedReesAlgebra K d U : Set Γ(W, U)[T;T⁻¹])
    let A'' := Algebra.adjoin Γ(W'', U'')
      (weightedReesAlgebra (K.comap g) d U'' : Set Γ(W'', U'')[T;T⁻¹])
    ∀ φ : Γ(W'', U'') ⊗[Γ(W, U)] A →ₐ[Γ(W'', U'')] A'',
      (∀ (r : Γ(W'', U'')) (a : A), (φ (r ⊗ₜ a) : Γ(W'', U'')[T;T⁻¹]) =
        C r * AddMonoidAlgebra.mapRingHom ℤ (g.appLE U.1 U''.1 hU).hom (a : Γ(W, U)[T;T⁻¹])) →
      φ.Finite := by
  letI : Algebra Γ(W, U) Γ(W'', U'') := (g.appLE U.1 U''.1 hU).hom.toAlgebra
  intro A A'' φ hφ
  have hd := hK''.pos
  obtain ⟨A0, hA0, hfg, -, -⟩ :=
    IsToroidalCentre.exists_fg_subalgebra_eq_weightedReesAlgebra hB'' hW'' hK'' U''
  have hset : ((weightedReesAlgebra (K.comap g) d U'' : Submodule _ _) :
      Set Γ(W'', U'')[T;T⁻¹]) = (A0 : Set Γ(W'', U'')[T;T⁻¹]) := by
    rw [← hA0]; rfl
  have hA''eq : A'' = A0 := by
    show Algebra.adjoin _ _ = A0
    rw [hset, Algebra.adjoin_eq]
  have hft : Algebra.FiniteType Γ(W'', U'') A'' := by
    rw [hA''eq]; exact (Subalgebra.fg_iff_finiteType A0).1 hfg
  have hFT : φ.toRingHom.FiniteType := by
    refine RingHom.FiniteType.of_comp_finiteType
      (f := algebraMap Γ(W'', U'') (Γ(W'', U'') ⊗[Γ(W, U)] A)) ?_
    have h2 := (RingHom.finiteType_algebraMap).2 hft
    rw [← AlgHom.comp_algebraMap φ] at h2
    exact h2
  let Q : Subalgebra Γ(W'', U'') Γ(W'', U'')[T;T⁻¹] := (A''.val.comp φ).range
  have hgen : ∀ s ∈ insert (T 1) ((fun k ↦ C k * T (-(d : ℤ))) ''
      ((K.comap g).ideal U'' : Set Γ(W'', U''))), s ∈ Q := by
    have hT : (T 1 : Γ(W'', U'')[T;T⁻¹]) ∈ Q := by
      have hTA : (T 1 : Γ(W, U)[T;T⁻¹]) ∈ A :=
        Algebra.subset_adjoin
          (mem_weightedReesAlgebra_of_mem_gens K hd U (Set.mem_insert _ _))
      refine ⟨1 ⊗ₜ ⟨T 1, hTA⟩, ?_⟩
      change ((φ _ : A'') : Γ(W'', U'')[T;T⁻¹]) = _
      rw [hφ, map_T]
      simp
    have hC : ∀ k'' ∈ (K.comap g).ideal U'',
        (C k'' * T (-(d : ℤ)) : Γ(W'', U'')[T;T⁻¹]) ∈ Q := by
      intro k'' hk''
      rw [Stacks.IdealSheaf.ideal_comap_appLE K g U U'' hU] at hk''
      induction hk'' using Submodule.span_induction with
      | mem x hx =>
        obtain ⟨k, hk, rfl⟩ := hx
        have hkA : (C k * T (-(d : ℤ)) : Γ(W, U)[T;T⁻¹]) ∈ A :=
          Algebra.subset_adjoin (mem_weightedReesAlgebra_of_mem_gens K hd U
            (Set.mem_insert_of_mem _ ⟨k, hk, rfl⟩))
        refine ⟨1 ⊗ₜ ⟨_, hkA⟩, ?_⟩
        change ((φ _ : A'') : Γ(W'', U'')[T;T⁻¹]) = _
        rw [hφ, map_C_mul_T]
        simp
      | zero => simpa using Q.zero_mem
      | add x y _ _ hx hy =>
        have := Q.add_mem hx hy
        rwa [← add_mul, ← map_add] at this
      | smul r x _ hx =>
        have h1 : (C r : Γ(W'', U'')[T;T⁻¹]) ∈ Q := Q.algebraMap_mem r
        have := Q.mul_mem h1 hx
        simpa [smul_eq_mul, map_mul, mul_assoc] using this
    intro s hs
    rcases hs with rfl | ⟨k, hk, rfl⟩
    · exact hT
    · exact hC k hk
  have hBQ : Algebra.adjoin Γ(W'', U'') (insert (T 1) ((fun k ↦ C k * T (-(d : ℤ))) ''
      ((K.comap g).ideal U'' : Set Γ(W'', U'')))) ≤ Q := Algebra.adjoin_le hgen
  have hInt : φ.toRingHom.IsIntegral := by
    intro y
    refine RingHom.IsIntegralElem.of_map
      (g := (A''.val : A'' →ₐ[Γ(W'', U'')] _).toRingHom) Subtype.val_injective ?_
    refine isIntegralElem_of_isIntegral_subalgebra (R := Γ(W'', U''))
      ((A''.val : A'' →ₐ[Γ(W'', U'')] _).toRingHom.comp φ.toRingHom)
      (Algebra.adjoin Γ(W'', U'') (insert (T 1) ((fun k ↦ C k * T (-(d : ℤ))) ''
        ((K.comap g).ideal U'' : Set Γ(W'', U''))))) ?_ ?_
    · intro b hb
      obtain ⟨x, hx⟩ := hBQ hb
      exact ⟨x, hx⟩
    · have hy : (y : Γ(W'', U'')[T;T⁻¹]) ∈ A0 := (SetLike.ext_iff.1 hA''eq _).1 y.2
      have hy1 : (y : Γ(W'', U'')[T;T⁻¹]) ∈
          ((weightedReesAlgebra (K.comap g) d U'' : Submodule _ _) :
            Set Γ(W'', U'')[T;T⁻¹]) := by
        rw [hset]; exact hy
      have hy2 : (y : Γ(W'', U'')[T;T⁻¹]) ∈ ((integralClosure
          (Algebra.adjoin Γ(W'', U'') (insert (T 1) ((fun k ↦ C k * T (-(d : ℤ))) ''
            ((K.comap g).ideal U'' : Set Γ(W'', U''))))) Γ(W'', U'')[T;T⁻¹] :
          Subalgebra _ Γ(W'', U'')[T;T⁻¹]) : Set Γ(W'', U'')[T;T⁻¹]) := by
        rw [integralClosure_adjoin_eq_weightedReesAlgebra (K.comap g) hd U'']
        exact hy1
      exact (mem_integralClosure_iff _ _).1 hy2
  exact RingHom.Finite.of_isIntegral_of_finiteType hInt hFT

end MMP
