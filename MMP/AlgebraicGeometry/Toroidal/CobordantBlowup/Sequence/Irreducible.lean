module
public import Mathlib
public import MMP.Attr
public import MMP.AlgebraicGeometry.Toroidal.CobordantBlowup.Sequence.Defs
public import MMP.AlgebraicGeometry.Toroidal.CobordantBlowup.IsoOffCentre
public import MMP.AlgebraicGeometry.Toroidal.LogSmooth.DenseComplBoundary
public import MMP.AlgebraicGeometry.Toroidal.CobordantBlowup.Centre.WeightedSectionIdealQuasiCoherent
public import MMP.AlgebraicGeometry.Toroidal.CobordantBlowup.Centre.ReesVertexIdeal

/-!
# Cobordant sequences off their centres are irreducible

Let `B` be a scheme over a field `k` and let `W` be an irreducible log smooth `B`-scheme
(`IsLogSmoothOver`). Consider a cobordant sequence `(W_n, T_n) → ⋯ → (W_0, 1)` with `W_0 = W`
(`CobordantSequence`): the torus `T_i = 𝔾ₘ^i` acts on `W_i`, and each map `σ_{i+1} : W_{i+1} → W_i`
is a cobordant blow-up (`IsCobordantBlowup`) along a weighted ideal `K_i^{1/d_i}` on `W_i`, its
centre, with exceptional coordinate `s ∈ Γ(W_{i+1}, ⊤)`. Suppose that `V(K_i) ≠ W_i` whenever `W_i`
is irreducible (`0 ≤ i < n`). Then `W_n` is irreducible.

The proof is by induction on `n`. If `W_i` is irreducible, then `U_i = W_i ∖ V(K_i)` is a
nonempty, hence dense, open subset, and `σ_{i+1}⁻¹(U_i) ≅ U_i × 𝔾ₘ` is irreducible
(`IsCobordantBlowup.exists_iso_pullback_off_support`). It contains `W_{i+1} ∖ V(s)`: a point with
`s ≠ 0` lying over `V(K_i)` would lie in the vertex `V(A_{>0} · A)`, where `A` is the Rees algebra
of `K_i^{1/d_i}` and `A_{>0}` its part of positive degree (`weightedReesVertexIdeal`), and
`W_{i+1}` avoids the vertex. Since `V(s)` lies in the toroidal boundary `D_{W_{i+1}}`, whose
complement is dense (`IsLogSmoothOver.dense_compl_support`), `σ_{i+1}⁻¹(U_i)` is dense in
`W_{i+1}`, so `W_{i+1}` is irreducible.

## Main results

* `CobordantSequence.irreducibleSpace`: the last scheme of a cobordant sequence on an irreducible
  log smooth `B`-scheme is irreducible, provided no centre on an irreducible stage has support the
  whole stage.

## Implementation notes

A cobordant sequence is an inductive family, so the hypothesis on its centres is computed by
recursion on the sequence: it is `True` on the sequence of length `0`, and extending a sequence
ending at `W_i` by a blow-up along a centre `K^{1/d}` on `W_i` adds the condition
`IrreducibleSpace W_i → (V(K) : Set W_i) ≠ Set.univ`, with `V(K) = K.support`.

## References

* [J. Włodarczyk, *Functorial resolution except for toroidal locus. Toroidal compactification*,
  arXiv:2007.13846]
-/

public section

open CategoryTheory MonoidalCategory CartesianMonoidalCategory Limits AlgebraicGeometry
  LaurentPolynomial

universe u

namespace MMP

private lemma laurent_eq_sum {R : Type*} [CommRing R] (a : R[T;T⁻¹]) :
    a = ∑ n ∈ a.coeff.support, C (a.coeff n) * T n := by
  conv_lhs => rw [← AddMonoidAlgebra.sum_single a]
  rw [Finsupp.sum]
  refine Finset.sum_congr rfl fun n _ => ?_
  rw [← single_eq_C_mul_T]

private lemma coeff_eq_zero_of_mem_span {R : Type*} [CommRing R] {a : R[T;T⁻¹]}
    (ha : a ∈ Submodule.span R (T '' Set.Iio (0:ℤ))) {n : ℤ} (hn : 0 ≤ n) : a.coeff n = 0 := by
  induction ha using Submodule.span_induction with
  | mem x hx =>
    obtain ⟨m, hm, rfl⟩ := hx
    have : (T m : R[T;T⁻¹]) = AddMonoidAlgebra.single m 1 := rfl
    rw [this]
    have : m ≠ n := by intro h; subst h; exact absurd hm (by simpa using hn)
    simp [AddMonoidAlgebra.coeff_single, Finsupp.single_apply, this]
  | zero => simp
  | add x y _ _ hx hy => simp [AddMonoidAlgebra.coeff_add, hx, hy]
  | smul r x _ hx => simp [AddMonoidAlgebra.coeff_smul, hx]

section Vertex

variable {X : Scheme.{u}} (K : X.IdealSheafData) {d : ℕ} (U : X.affineOpens)

/-- A section of weight `e > 0` of `K^{1/d}` has a power in `K`. -/
private lemma exists_pow_mem_of_mem_weightedSectionIdeal (hd : 0 < d) {e : ℤ} (he : 0 < e)
    {g : Γ(X, U)} (hg : g ∈ (weightedSectionIdeal K d e).ideal U) :
    ∃ N : ℕ, g ^ N ∈ K.ideal U := by
  have h1 := ((coe_weightedSectionIdeal_ideal_and_exists_subalgebra K hd).1 e U)
  have hg' : g ∈ ((weightedSectionIdeal K d e).ideal U : Set Γ(X, U)) := hg
  rw [h1] at hg'
  obtain ⟨p, hmon, hev, hco⟩ := hg'
  refine ⟨d * p.natDegree, ?_⟩
  set n := p.natDegree with hn
  set x := g ^ d with hx
  have hsum : p.eval x = ∑ i ∈ Finset.range (n + 1), p.coeff i * x ^ i := by
    rw [Polynomial.eval_eq_sum_range]
  rw [Finset.sum_range_succ, hmon.coeff_natDegree, one_mul] at hsum
  rw [hev] at hsum
  have hxn : x ^ n = -∑ i ∈ Finset.range n, p.coeff i * x ^ i := by
    linear_combination (-1 : Γ(X, U)) * hsum
  have : g ^ (d * n) = x ^ n := by rw [hx, ← pow_mul]
  rw [this, hxn]
  refine Ideal.neg_mem_iff _ |>.2 (Ideal.sum_mem _ fun i hi => ?_)
  refine Ideal.mul_mem_right _ _ ?_
  have hi' : n - i ≠ 0 := by
    have := Finset.mem_range.1 hi; omega
  have := hco i
  rw [Scheme.IdealSheafData.ideal_pow] at this
  have hm : e.toNat ≠ 0 := by omega
  exact (Ideal.pow_le_self hm) ((Ideal.pow_le_self hi') this)

private lemma C_mul_T_mem_rees (d : ℕ) {e : ℤ} {g : Γ(X, U)}
    (hg : g ∈ (weightedSectionIdeal K d e).ideal U) :
    (C g * T (-e) : Γ(X, U)[T;T⁻¹]) ∈ weightedReesAlgebra K d U := by
  intro e'
  rw [← single_eq_C_mul_T, AddMonoidAlgebra.coeff_single, Finsupp.single_apply]
  split_ifs with h
  · have : e' = e := by omega
    subst this; exact hg
  · exact Ideal.zero_mem _

private lemma T_one_pow {R : Type*} [CommRing R] (n : ℕ) : (T 1 : R[T;T⁻¹]) ^ n = T n := by
  rw [T_pow]; simp

/-- A prime ideal of a subalgebra containing the Rees algebra, not containing `s = T` and
containing `K`, contains the ideal of the vertex. -/
private theorem vertex_subset_prime (hd : 0 < d)
    (A : Subalgebra Γ(X, U) Γ(X, U)[T;T⁻¹])
    (hA : (weightedReesAlgebra K d U : Set Γ(X, U)[T;T⁻¹]) ⊆ A)
    (P : Ideal A) [P.IsPrime] (t : A)
    (ht : (t : Γ(X, U)[T;T⁻¹]) = T 1) (htP : t ∉ P)
    (hK : ∀ g ∈ K.ideal U, algebraMap Γ(X, U) A g ∈ P) :
    ∀ y ∈ weightedReesVertexIdeal K d U, ∃ x ∈ P, (x : Γ(X, U)[T;T⁻¹]) = y := by
  let S : AddSubgroup Γ(X, U)[T;T⁻¹] := P.toAddSubgroup.map (A.val : A →+ Γ(X, U)[T;T⁻¹])
  have hS : ∀ y, y ∈ S ↔ ∃ x ∈ P, (x : Γ(X, U)[T;T⁻¹]) = y := fun y => by
    rw [AddSubgroup.mem_map]; exact Iff.rfl
  have mono : ∀ e : ℤ, 0 < e → ∀ g ∈ (weightedSectionIdeal K d e).ideal U,
      (C g * T (-e) : Γ(X, U)[T;T⁻¹]) ∈ S := by
    intro e he g hg
    rw [hS]
    have hm : (C g * T (-e) : Γ(X, U)[T;T⁻¹]) ∈ A := hA (C_mul_T_mem_rees K U d hg)
    refine ⟨⟨_, hm⟩, ?_, rfl⟩
    obtain ⟨N, hN⟩ := exists_pow_mem_of_mem_weightedSectionIdeal K U hd he hg
    have h1 : (algebraMap Γ(X, U) A g) ^ N ∈ P := by
      rw [← map_pow]; exact hK _ hN
    have h2 : algebraMap Γ(X, U) A g ∈ P := Ideal.IsPrime.mem_of_pow_mem inferInstance N h1
    have h3 : (⟨_, hm⟩ : A) * t ^ e.toNat = algebraMap Γ(X, U) A g := by
      apply Subtype.ext
      show (C g * T (-e) : Γ(X, U)[T;T⁻¹]) * (t : Γ(X, U)[T;T⁻¹]) ^ e.toNat = C g
      rw [ht, T_one_pow, mul_assoc, ← T_add]
      have : -e + (e.toNat : ℤ) = 0 := by omega
      rw [this, T_zero, mul_one]
    have h4 : (⟨_, hm⟩ : A) * t ^ e.toNat ∈ P := by rw [h3]; exact h2
    rcases (Ideal.IsPrime.mem_or_mem inferInstance h4) with h | h
    · exact h
    · exact absurd (Ideal.IsPrime.mem_of_pow_mem inferInstance _ h) htP
  have key : ∀ a ∈ weightedReesAlgebra K d U ⊓ Submodule.span Γ(X, U) (T '' Set.Iio (0 : ℤ)),
      a ∈ S := by
    rintro a ⟨haR, haS⟩
    rw [laurent_eq_sum a]
    refine AddSubgroup.sum_mem _ fun n hn => ?_
    have hn0 : n < 0 := by
      by_contra h
      have := coeff_eq_zero_of_mem_span haS (not_lt.1 h)
      exact (Finsupp.mem_support_iff.1 hn) this
    have := mono (-n) (by omega) (a.coeff n) (by
      have := haR (-n)
      simpa using this)
    simpa using this
  intro y hy
  rw [← hS]
  refine Submodule.mul_induction_on hy ?_ ?_
  · intro a ha b hb
    obtain ⟨x, hx, hxa⟩ := (hS a).1 (key a ha)
    rw [hS]
    exact ⟨x * ⟨b, hA hb⟩, P.mul_mem_right _ hx, by simp [hxa]⟩
  · intro y1 y2 h1 h2
    exact add_mem h1 h2

end Vertex

section Geom

variable {k : Type u} [Field k] {W W' : Scheme.{u}} {p : W ⟶ Spec (.of k)}
  {K : W.IdealSheafData} {d : ℕ} {σ : W' ⟶ W} {s : Γ(W', ⊤)}
  [ModObj ((Spec (.of k[T;T⁻¹])).asOver (Spec (.of k))) (Over.mk (σ ≫ p))]

set_option maxHeartbeats 1000000 in
/-- A point of the cobordant blow-up lying over the centre has `s = 0`: otherwise it would lie in
the vertex. -/
private theorem mem_zeroLocus_of_mem_support (hσ : IsCobordantBlowup p K d σ s) (hd : 0 < d)
    (x : W') (hx : σ x ∈ K.support) : x ∈ W'.zeroLocus ({s} : Set Γ(W', ⊤)) := by
  rw [Scheme.mem_zeroLocus_iff]
  intro f hf
  rw [Set.mem_singleton_iff] at hf
  rw [hf]
  intro hxs
  obtain ⟨_, ⟨U, hU, rfl⟩, hxU, -⟩ := W.isBasis_affineOpens.exists_subset_of_mem_open
    (Set.mem_univ (σ x)) isOpen_univ
  have hxU' : x ∈ σ ⁻¹ᵁ U := hxU
  have hch := hσ.exists_chart ⟨U, hU⟩
  have hA : (weightedReesAlgebra K d ⟨U, hU⟩ : Set Γ(W, U)[T;T⁻¹]) ⊆
      Algebra.adjoin Γ(W, U) (weightedReesAlgebra K d ⟨U, hU⟩ : Set Γ(W, U)[T;T⁻¹]) :=
    Algebra.subset_adjoin
  generalize Algebra.adjoin Γ(W, U) (weightedReesAlgebra K d ⟨U, hU⟩ : Set Γ(W, U)[T;T⁻¹]) = A
    at hA hch
  obtain ⟨j, himm, hrange, hcomp, ⟨x₀, hx₀, hxs₀⟩, -⟩ := hch
  let y : (σ ⁻¹ᵁ U).toScheme := ⟨x, hxU'⟩
  have hs : y ∈ (σ ⁻¹ᵁ U).ι ⁻¹ᵁ W'.basicOpen s := hxs
  rw [Scheme.preimage_basicOpen] at hs
  have h1 : j y ∈ (Spec (.of A)).basicOpen ((Scheme.ΓSpecIso (.of A)).inv x₀) := by
    have : y ∈ (σ ⁻¹ᵁ U).toScheme.basicOpen (j.appTop ((Scheme.ΓSpecIso (.of A)).inv x₀)) := by
      rw [hxs₀]; exact hs
    have e := Scheme.preimage_basicOpen j (U := ⊤) ((Scheme.ΓSpecIso (.of A)).inv x₀)
    have h' : y ∈ j ⁻¹ᵁ (Spec (.of A)).basicOpen ((Scheme.ΓSpecIso (.of A)).inv x₀) := by
      rw [e]; exact this
    exact h'
  rw [basicOpen_eq_of_affine] at h1
  replace h1 : x₀ ∉ (j y).asIdeal := (PrimeSpectrum.mem_basicOpen x₀ (j y)).1 h1
  have h2 : j y ∈ ((Spec (.of A)).zeroLocus (U := ⊤)
      ((Scheme.ΓSpecIso (.of A)).inv '' {x | ↑x ∈ weightedReesVertexIdeal K d ⟨U, hU⟩}))ᶜ := by
    rw [← hrange]; exact ⟨y, rfl⟩
  rw [Set.mem_compl_iff, Scheme.mem_zeroLocus_iff] at h2
  simp only [not_forall, not_not] at h2
  obtain ⟨_, ⟨v, hv, rfl⟩, hjv⟩ := h2
  rw [basicOpen_eq_of_affine] at hjv
  replace hjv : v ∉ (j y).asIdeal := (PrimeSpectrum.mem_basicOpen v (j y)).1 hjv
  have hK : ∀ g ∈ K.ideal ⟨U, hU⟩, algebraMap Γ(W, U) A g ∈ (j y).asIdeal := by
    intro g hg
    by_contra hgn
    have hpt := congrArg (fun F : (σ ⁻¹ᵁ U).toScheme ⟶ Spec (.of Γ(W, U)) => F y) hcomp
    simp only [Scheme.Hom.comp_apply] at hpt
    have hrest : (σ ∣_ U ≫ Scheme.Opens.ι U) y = σ x := by
      rw [morphismRestrict_ι]; rfl
    have hw : (hU.fromSpec) ((Spec.map (CommRingCat.ofHom (algebraMap Γ(W, U) A))) (j y)) =
        σ x := by
      rw [← hrest, ← hpt, ← hU.isoSpec_inv_ι, Scheme.Hom.comp_apply, Scheme.Hom.comp_apply,
        ← Scheme.Hom.comp_apply hU.isoSpec.hom hU.isoSpec.inv]
      simp
    have hqmem : (Spec.map (CommRingCat.ofHom (algebraMap Γ(W, U) A))) (j y) ∈
        PrimeSpectrum.basicOpen g := by
      exact (PrimeSpectrum.mem_basicOpen g
        ((Spec.map (CommRingCat.ofHom (algebraMap Γ(W, U) A))) (j y))).2 hgn
    have hmem : σ x ∈ W.basicOpen g := by
      have h' : (Spec.map (CommRingCat.ofHom (algebraMap Γ(W, U) A))) (j y) ∈
          hU.fromSpec ⁻¹ᵁ W.basicOpen g := by
        rw [hU.fromSpec_preimage_basicOpen]; exact hqmem
      rw [← hw]; exact h'
    have hz : σ x ∈ W.zeroLocus (K.ideal ⟨U, hU⟩ : Set Γ(W, U)) :=
      (Scheme.IdealSheafData.mem_support_iff_of_mem hxU).1 hx
    exact (Scheme.mem_zeroLocus_iff _ _ _ |>.1 hz) g hg hmem
  haveI : (j y).asIdeal.IsPrime := (j y).isPrime
  obtain ⟨z, hz, hzv⟩ := vertex_subset_prime K ⟨U, hU⟩ hd A hA (j y).asIdeal x₀ hx₀ h1 hK _ hv
  exact hjv (by rw [show v = z from Subtype.ext hzv.symm]; exact hz)

/-- The square exhibiting `R[T;T⁻¹]` as `R ⊗_k k[T;T⁻¹]`. -/
private lemma isPullback_laurent' {k R : Type u} [CommRing k] [CommRing R] [Algebra k R] :
    IsPullback (Spec.map (CommRingCat.ofHom (algebraMap R R[T;T⁻¹])))
      (Spec.map (CommRingCat.ofHom (AddMonoidAlgebra.mapRingHom ℤ (algebraMap k R))))
      (Spec.map (CommRingCat.ofHom (algebraMap k R)))
      (Spec.map (CommRingCat.ofHom (algebraMap k k[T;T⁻¹]))) := by
  letI : Algebra k[T;T⁻¹] R[T;T⁻¹] := AddMonoidAlgebra.algebraAddMonoidAlgebra
  haveI : IsScalarTower k k[T;T⁻¹] R[T;T⁻¹] := IsScalarTower.of_algebraMap_eq fun x => by
    apply LaurentPolynomial.ext
    intro n
    simp [AddMonoidAlgebra.algebraAddMonoidAlgebra]
    split_ifs <;> simp
  haveI : IsScalarTower k R R[T;T⁻¹] := inferInstance
  haveI : Algebra.IsPushout k R k[T;T⁻¹] R[T;T⁻¹] := AddMonoidAlgebra.instIsPushout
  exact isPullback_SpecMap_of_isPushout _ _ _ _
    (CommRingCat.isPushout_of_isPushout k R k[T;T⁻¹] R[T;T⁻¹])

private lemma irreducibleSpace_of_iso {X Y : Scheme.{u}} (e : X ≅ Y) [IrreducibleSpace Y] :
    IrreducibleSpace X :=
  Function.Surjective.irreducibleSpace (f := e.inv.base) e.inv.continuous e.inv.surjective

/-- The projection `𝔾ₘ → Spec k` is geometrically irreducible. -/
private instance geometricallyIrreducible_laurent :
    GeometricallyIrreducible (Spec.map (CommRingCat.ofHom (algebraMap k k[T;T⁻¹]))) := by
  constructor
  rw [geometrically_iff_of_commRing]
  intro K _ _ Y fst snd h
  have hp := isPullback_laurent' (k := k) (R := K)
  let e : Y ≅ Spec (.of K[T;T⁻¹]) := h.isoIsPullback _ _ hp.flip
  haveI : IsDomain K[T;T⁻¹] := inferInstance
  haveI : IrreducibleSpace (Spec (.of K[T;T⁻¹])) := inferInstance
  exact irreducibleSpace_of_iso e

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

/-- **One step.** If the centre of a cobordant blow-up `σ : W' ⟶ W` does not contain the
irreducible `W`, and the complement of a closed `D ⊇ V(s)` is dense in `W'`, then `W'` is
irreducible. -/
private theorem irreducibleSpace_of_cobordantBlowup (hσ : IsCobordantBlowup p K d σ s)
    (hd : 0 < d) [IrreducibleSpace W] (hK : (K.support : Set W) ≠ Set.univ)
    (D : W'.IdealSheafData) (hD : Dense ((D.support : Set W')ᶜ))
    (hsD : ∀ x : W', x ∈ W'.zeroLocus ({s} : Set Γ(W', ⊤)) → x ∈ D.support) :
    IrreducibleSpace W' := by
  let Wo : W.Opens := K.support.compl
  obtain ⟨w, hw⟩ : ∃ w : W, w ∉ K.support := by
    by_contra h
    simp only [not_exists, not_not] at h
    exact hK (Set.eq_univ_of_forall h)
  haveI : Nonempty Wo.toScheme := ⟨⟨w, hw⟩⟩
  haveI : IrreducibleSpace Wo.toScheme := Wo.ι.isOpenEmbedding.irreducibleSpace
  obtain ⟨e, -⟩ := IsCobordantBlowup.exists_iso_pullback_off_support hσ hd K
  haveI : IrreducibleSpace (σ ⁻¹ᵁ Wo).toScheme := irreducibleSpace_of_iso e
  have hirr : IsIrreducible (Set.range (σ ⁻¹ᵁ Wo).ι) := by
    rw [← Set.image_univ]
    exact (irreducibleSpace_def _ |>.1 inferInstance).image _ (σ ⁻¹ᵁ Wo).ι.continuous.continuousOn
  have hsub : (D.support : Set W')ᶜ ⊆ Set.range (σ ⁻¹ᵁ Wo).ι := by
    intro x hx
    have h1 : x ∉ W'.zeroLocus ({s} : Set Γ(W', ⊤)) := fun h => hx (hsD x h)
    have h2 : σ x ∉ K.support := fun h => h1 (mem_zeroLocus_of_mem_support hσ hd x h)
    rw [Scheme.Opens.range_ι]
    exact h2
  have hdense : Dense (Set.range (σ ⁻¹ᵁ Wo).ι) := hD.mono hsub
  rw [irreducibleSpace_def]
  have := hirr.closure
  rwa [hdense.closure_eq] at this

end Geom

/-- **Cobordant sequences off their centres are irreducible.** Let `S` be a cobordant sequence on
an irreducible log smooth `B`-scheme `W`, ending at `X`, such that each centre `K^{1/d}` on a stage
`W_i` has `V(K) ≠ W_i` whenever `W_i` is irreducible. Then `X` is irreducible. -/
@[mmp "lem_tzn1_free_off_centres_irreducible"]
public theorem CobordantSequence.irreducibleSpace {k : Type u} [Field k] {B W : Scheme.{u}}
    {sB : B ⟶ Spec (.of k)} {DB : Mori.Divisor B} {f : W ⟶ B} {DW : W.IdealSheafData}
    [IrreducibleSpace W] {n : ℕ} {X : Scheme.{u}} {fX : X ⟶ B} {DX : X.IdealSheafData}
    {act : ModObj (Nat.rec (motive := fun _ ↦ Mon (Over (Spec (.of k)))) (𝟙_ _)
      (fun _ G ↦ G ⊗ Mon.mk ((Spec (.of k[T;T⁻¹])).asOver (Spec (.of k)))) n).X
      (Over.mk (fX ≫ sB))}
    {s : Fin n → Γ(X, ⊤)} (S : CobordantSequence sB DB f DW n X fX DX act s)
    (hK : CobordantSequence.rec (motive := fun _ _ _ _ _ _ _ ↦ Prop)
      (fun _ ↦ True)
      (fun {_ Y _ _ _ _} _ K _ _ _ _ {_} _ _ _ _ _ _ _ _ ih ↦
        ih ∧ (IrreducibleSpace Y → (K.support : Set Y) ≠ Set.univ)) S) :
    IrreducibleSpace X := by
  revert hK
  induction S with
  | nil hW => intro _; infer_instance
  | snoc S K d hKc comap_K comap_wsi σ s act' isCB smul_comp smul_s hX' hact' ih =>
    intro hK'
    obtain ⟨hKih, hKX⟩ := hK'
    haveI := ih hKih
    obtain ⟨inst, -, hCB⟩ := isCB
    refine irreducibleSpace_of_cobordantBlowup hCB hKc.pos (hKX inferInstance) _
      hX'.dense_compl_support ?_
    intro x hx
    rw [Scheme.IdealSheafData.support_radical, mem_support_inf_iff]
    right
    rw [← SetLike.mem_coe, Scheme.IdealSheafData.coe_support_ofIdealTop, Scheme.zeroLocus_span]
    exact hx

end MMP

end
