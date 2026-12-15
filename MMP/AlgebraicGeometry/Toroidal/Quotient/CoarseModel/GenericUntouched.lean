module
public import Mathlib
public import MMP.Attr
public import MMP.AlgebraicGeometry.Toroidal.CobordantBlowup.Sequence.Defs
public import MMP.AlgebraicGeometry.Toroidal.QuotientTower.UntouchedLocus
public import MMP.AlgebraicGeometry.Toroidal.QuotientTower.UntouchedTorusBundle

/-!
# Points off the boundary lie over the untouched locus

Let `(W_n, T_n) → ⋯ → (W_0, T_0 = 1)` be a cobordant sequence with blow-ups
`σ_{i+1} : W_{i+1} → W_i`, composite `σ_{n,0} : W_n → W_0` and untouched locus
`U = W_0 ∖ ⋃_{i < n} σ_{i,0}(V(K_i))` (`CobordantSequence.untouchedLocus`). If `ζ ∈ W_n` does not
lie on the boundary `D_{W_n}`, then `σ_{n,0}(ζ) ∈ U`. In particular this holds for the generic
point `ζ` of an irreducible closed subset `Z ⊆ W_n` not contained in `D_{W_n}`.

The exceptional coordinate `s_{i+1}` of `σ_{i+1}` cuts out a part of the boundary, so it does not
vanish at the image `ζ_{i+1}` of `ζ` in `W_{i+1}`; a point of the cobordant blow-up at which the
exceptional coordinate does not vanish lies off the vertex, hence over the complement of the
centre `V(K_i)`. Over the untouched locus of the truncated sequence the sequence is a trivial
torus bundle and the centre is a product `F × T_i`, so `ζ_i ∉ V(K_i)` gives
`σ_{n,0}(ζ) ∉ σ_{i,0}(V(K_i))`.

## Main results

* `CobordantSequence.base_mem_untouchedLocus_of_notMem_support`: a point of `W_n` off the boundary
  `D_{W_n}` maps into the untouched locus under `σ_{n,0}`.

## Implementation notes

* Włodarczyk states the result for the generic point `ζ` of an irreducible closed subset
  `Z ⊆ W_n` with `Z ⊄ D_{W_n}`. As `D_{W_n}` is closed, `Z ⊄ D_{W_n}` is equivalent to
  `ζ ∉ D_{W_n}`, and every point `ζ` is the generic point of `Z = closure {ζ}`; so the result is
  stated for an arbitrary point `ζ ∉ D_{W_n}`.
* The composite `σ_{n,0} = σ_1 ∘ ⋯ ∘ σ_n : W_n ⟶ W_0` is computed by recursion on the sequence,
  as in `CobordantSequence.untouchedLocus`.
* A point of the cobordant blow-up off the exceptional divisor lies off the vertex of the Rees
  algebra, so some positive-degree homogeneous element `g s^{-e}` with `g ∈ J_e` does not vanish
  there; as `g s^{-e} · s^e = g` and `J_e ⊆ √K` for `e > 0`, the image of the point lies off
  `V(K)`.

## References

* [J. Włodarczyk, *Functorial resolution except for toroidal locus. Toroidal compactification*]
-/

@[expose] public section

open CategoryTheory MonoidalCategory CartesianMonoidalCategory AlgebraicGeometry LaurentPolynomial

universe u

namespace MMP

attribute [local instance] Hom.monoid

section Algebra

variable {X : Scheme.{u}} (K : X.IdealSheafData) (d : ℕ) (U : X.affineOpens)

/-- For `e > 0`, the sections of weight `e` of `K^{1/d}` lie in every prime containing `K`. -/
private lemma weightedSectionIdeal_le_prime (e : ℤ) (he : 0 < e) (P : Ideal Γ(X, U))
    [hP : P.IsPrime] (hKP : K.ideal U ≤ P) : (weightedSectionIdeal K d e).ideal U ≤ P := by
  refine (Scheme.IdealSheafData.ideal_ofIdeals_le _ U).trans (Ideal.span_le.2 ?_)
  rintro g ⟨p, hp, hev, hco⟩
  have hpow : ∀ i, i < p.natDegree → p.coeff i ∈ P := by
    intro i hi
    have h := hco i
    rw [Scheme.IdealSheafData.ideal_pow, Pi.pow_apply, ← pow_mul] at h
    refine hKP (Ideal.pow_le_self ?_ h)
    exact Nat.mul_ne_zero (by omega) (by omega)
  have hN : (g ^ d) ^ p.natDegree ∈ P := by
    rw [Polynomial.eval_eq_sum_range, Finset.sum_range_succ, hp.coeff_natDegree, one_mul] at hev
    have : (g ^ d) ^ p.natDegree = -∑ i ∈ Finset.range p.natDegree, p.coeff i * (g ^ d) ^ i := by
      linear_combination hev
    rw [this]
    exact P.neg_mem (P.sum_mem fun i hi => P.mul_mem_right _ (hpow i (Finset.mem_range.1 hi)))
  exact hP.mem_of_pow_mem _ (by rwa [← pow_mul] at hN)

private lemma coeff_C_mul_T_apply' {R : Type*} [CommRing R] (g : R) (n m : ℤ) :
    (C g * T n : R[T;T⁻¹]).coeff m = if m = n then g else 0 := by
  rw [← single_eq_C_mul_T, AddMonoidAlgebra.coeff_single, Finsupp.single_apply]
  simp [eq_comm]

private lemma monomial_mem_rees (n : ℤ) (g : Γ(X, U))
    (hg : g ∈ (weightedSectionIdeal K d (-n)).ideal U) :
    (C g * T n : Γ(X, U)[T;T⁻¹]) ∈ weightedReesAlgebra K d U := by
  intro e
  rw [coeff_C_mul_T_apply']
  by_cases h : -e = n
  · rw [if_pos h]
    have : e = -n := by omega
    subst this; exact hg
  · rw [if_neg h]; exact Ideal.zero_mem _

private lemma T_one_pow_mul_monomial' {R : Type*} [CommRing R] (g : R) (a : ℕ) :
    (T 1 : R[T;T⁻¹]) ^ a * (C g * T (-(a : ℤ))) = C g := by
  rw [T_pow, mul_left_comm, ← T_add]; simp

private lemma coeff_eq_zero_of_mem_span {R : Type*} [CommRing R] (a : R[T;T⁻¹])
    (ha : a ∈ Submodule.span R (T '' Set.Iio 0)) : ∀ n : ℤ, 0 ≤ n → a.coeff n = 0 := by
  induction ha using Submodule.span_induction with
  | mem x hx =>
    obtain ⟨m, hm, rfl⟩ := hx
    intro n hn
    have := coeff_C_mul_T_apply' (1 : R) m n
    rw [map_one, one_mul] at this
    rw [this, if_neg (by simp at hm; omega)]
  | zero => intro n hn; rw [AddMonoidAlgebra.coeff_zero]; rfl
  | add x y _ _ hx hy =>
    intro n hn
    rw [AddMonoidAlgebra.coeff_add, Finsupp.add_apply, hx n hn, hy n hn, add_zero]
  | smul c x _ hx =>
    intro n hn
    rw [AddMonoidAlgebra.coeff_smul, Finsupp.smul_apply, hx n hn, smul_zero]

/-- The sections of the Rees algebra generate a subalgebra `A(J)(U)`. -/
private noncomputable abbrev ReesAdjoin : Subalgebra Γ(X, U) Γ(X, U)[T;T⁻¹] :=
  Algebra.adjoin Γ(X, U) (weightedReesAlgebra K d U : Set Γ(X, U)[T;T⁻¹])

/-- A prime of the Rees algebra not containing `s` and not containing an element of the vertex
ideal does not contain some `g` of weight `e > 0`. -/
private lemma exists_mem_not_mem_of_vertex
    (q : Ideal (ReesAdjoin K d U)) [hq : q.IsPrime]
    (xA : ReesAdjoin K d U) (hxA : (xA : Γ(X, U)[T;T⁻¹]) = T 1) (hx : xA ∉ q)
    (h : ReesAdjoin K d U) (hh : (h : Γ(X, U)[T;T⁻¹]) ∈ weightedReesVertexIdeal K d U)
    (hhq : h ∉ q) :
    ∃ (e : ℤ) (c : Γ(X, U)), 0 < e ∧ c ∈ (weightedSectionIdeal K d e).ideal U ∧
      algebraMap Γ(X, U) (ReesAdjoin K d U) c ∉ q := by
  classical
  have step1 : ∃ a : Γ(X, U)[T;T⁻¹], ∃ ha : a ∈ weightedReesAlgebra K d U ⊓
      Submodule.span Γ(X, U) (T '' Set.Iio 0),
      (⟨a, Algebra.subset_adjoin ha.1⟩ : ReesAdjoin K d U) ∉ q := by
    by_contra hcon
    push Not at hcon
    let Qs : Submodule Γ(X, U) Γ(X, U)[T;T⁻¹] :=
      Submodule.map (ReesAdjoin K d U).val.toLinearMap (q.restrictScalars Γ(X, U))
    have hle : weightedReesVertexIdeal K d U ≤ Qs := by
      unfold weightedReesVertexIdeal
      refine Submodule.mul_le.2 fun m hm n hn => ?_
      refine ⟨⟨m, Algebra.subset_adjoin hm.1⟩ * ⟨n, Algebra.subset_adjoin hn⟩, ?_, rfl⟩
      exact q.mul_mem_right _ (hcon m hm)
    obtain ⟨a, haq, hae⟩ := hle hh
    have : a = h := Subtype.ext hae
    exact hhq (this ▸ haq)
  obtain ⟨a, ha, haq⟩ := step1
  have hneg : ∀ n : ℤ, 0 ≤ n → a.coeff n = 0 :=
    coeff_eq_zero_of_mem_span a ha.2
  have hc : ∀ n : ℤ, a.coeff n ∈ (weightedSectionIdeal K d (-n)).ideal U := fun n => by
    simpa using ha.1 (-n)
  let mono : ℤ → ReesAdjoin K d U := fun n =>
    ⟨C (a.coeff n) * T n, Algebra.subset_adjoin (monomial_mem_rees K d U n _ (hc n))⟩
  have hsum : (⟨a, Algebra.subset_adjoin ha.1⟩ : ReesAdjoin K d U) =
      ∑ n ∈ a.coeff.support, mono n := by
    apply Subtype.ext
    rw [AddSubmonoidClass.coe_finset_sum]
    show a = ∑ n ∈ a.coeff.support, C (a.coeff n) * T n
    conv_lhs => rw [← AddMonoidAlgebra.sum_single a]
    simp only [Finsupp.sum, single_eq_C_mul_T]
  obtain ⟨n, hnS, hnq⟩ : ∃ n ∈ a.coeff.support, mono n ∉ q := by
    by_contra hcon
    push Not at hcon
    exact haq (hsum ▸ q.sum_mem hcon)
  have hnneg : n < 0 := by
    by_contra hn
    exact (Finsupp.mem_support_iff.1 hnS) (hneg n (by omega))
  obtain ⟨m, rfl⟩ : ∃ m : ℕ, n = -(m : ℤ) := ⟨(-n).toNat, by omega⟩
  refine ⟨(m : ℤ), a.coeff (-(m : ℤ)), by omega, by simpa using hc (-(m : ℤ)), ?_⟩
  intro hmem
  have hxm : xA ^ m * mono (-(m : ℤ)) =
      algebraMap Γ(X, U) (ReesAdjoin K d U) (a.coeff (-(m : ℤ))) := by
    apply Subtype.ext
    show (xA : Γ(X, U)[T;T⁻¹]) ^ m * (C (a.coeff (-(m : ℤ))) * T (-(m : ℤ))) =
      C (a.coeff (-(m : ℤ)))
    rw [hxA]; exact T_one_pow_mul_monomial' _ m
  have hprod : xA ^ m * mono (-(m : ℤ)) ∈ q := by rw [hxm]; exact hmem
  rcases hq.mem_or_mem hprod with h1 | h1
  · exact hx (hq.mem_of_pow_mem _ h1)
  · exact hnq h1

end Algebra

section Blowup

private lemma mem_asIdeal_isoSpec_iff {W : Scheme.{u}} {U : W.Opens} (hU : IsAffineOpen U)
    (z : U) (f : Γ(W, U)) :
    f ∈ (hU.isoSpec.hom.base z).asIdeal ↔ (z : W) ∉ W.basicOpen f := by
  have e : hU.fromSpec.base (hU.isoSpec.hom.base z) = (z : W) :=
    congrArg (fun F => F.base z) hU.isoSpec_hom_fromSpec
  have h2 : hU.isoSpec.hom.base z ∈ PrimeSpectrum.basicOpen f ↔ (z : W) ∈ W.basicOpen f := by
    rw [← hU.fromSpec_preimage_basicOpen f, ← e]; rfl
  have h3 := PrimeSpectrum.mem_basicOpen f (hU.isoSpec.hom.base z)
  rw [← h2]
  exact ⟨fun hf hm => (h3.1 hm) hf, fun hn => by_contra fun hf => hn (h3.2 hf)⟩

/-- A point of the cobordant blow-up at which the exceptional coordinate does not vanish lies off
the vertex, hence over the complement of the centre. -/
private lemma blowup_base_notMem_support {k : Type u} [Field k] {W W' : Scheme.{u}}
    {p : W ⟶ Spec (.of k)} {K : W.IdealSheafData} {d : ℕ} {σ : W' ⟶ W} {s : Γ(W', ⊤)}
    [ModObj ((Spec (.of k[T;T⁻¹])).asOver (Spec (.of k))) (Over.mk (σ ≫ p))]
    (hσ : IsCobordantBlowup p K d σ s) {x : W'} (hx : x ∈ W'.basicOpen s) :
    σ.base x ∉ K.support := by
  intro hK
  obtain ⟨U, hU, hxU, -⟩ :=
    exists_isAffineOpen_mem_and_subset (x := σ.base x) (U := (⊤ : W.Opens)) trivial
  obtain ⟨j, hj, hrange, hcomm, ⟨xA, hxA, hxAs⟩, -⟩ := hσ.exists_chart ⟨U, hU⟩
  let x' : (σ ⁻¹ᵁ U).toScheme := ⟨x, hxU⟩
  let y := j.base x'
  have hy : y ∈ (j.opensRange : Set _) := ⟨x', rfl⟩
  rw [hrange] at hy
  have hy' : ¬ ∀ f ∈ ((Scheme.ΓSpecIso (.of (ReesAdjoin K d ⟨U, hU⟩))).inv ''
      {x | ↑x ∈ weightedReesVertexIdeal K d ⟨U, hU⟩}), y ∉
      (Spec (.of (ReesAdjoin K d ⟨U, hU⟩))).basicOpen f := by
    rw [← Scheme.mem_zeroLocus_iff]; exact hy
  push Not at hy'
  obtain ⟨_, ⟨h, hh, rfl⟩, hyh⟩ := hy'
  rw [basicOpen_eq_of_affine] at hyh
  replace hyh := (PrimeSpectrum.mem_basicOpen h y).1 hyh
  have hxq : xA ∉ y.asIdeal := by
    have hxb : x' ∈ (σ ⁻¹ᵁ U).ι ⁻¹ᵁ W'.basicOpen s := hx
    rw [Scheme.Hom.preimage_basicOpen_top, ← hxAs] at hxb
    have h1 : x' ∈ j ⁻¹ᵁ (Spec (.of (ReesAdjoin K d ⟨U, hU⟩))).basicOpen
        ((Scheme.ΓSpecIso (.of (ReesAdjoin K d ⟨U, hU⟩))).inv xA) := by
      rw [Scheme.Hom.preimage_basicOpen_top]; exact hxb
    have h2 : y ∈ (Spec (.of (ReesAdjoin K d ⟨U, hU⟩))).basicOpen
        ((Scheme.ΓSpecIso (.of (ReesAdjoin K d ⟨U, hU⟩))).inv xA) := h1
    rw [basicOpen_eq_of_affine] at h2
    exact (PrimeSpectrum.mem_basicOpen xA y).1 h2
  haveI : y.asIdeal.IsPrime := y.isPrime
  obtain ⟨e, c, he, hc, hcq⟩ :=
    exists_mem_not_mem_of_vertex K d ⟨U, hU⟩ y.asIdeal xA hxA hxq h hh hyh
  let z : U := (σ ∣_ U).base x'
  have hz : (z : W) = σ.base x := by
    have := congrArg (fun F => F.base x') (morphismRestrict_ι σ U)
    exact this
  have hP : ∀ f : Γ(W, U), f ∈ (hU.isoSpec.hom.base z).asIdeal ↔
      algebraMap Γ(W, U) (ReesAdjoin K d ⟨U, hU⟩) f ∈ y.asIdeal := by
    intro f
    have := congrArg (fun F => F.base x') hcomm
    have h' : hU.isoSpec.hom.base z = (Spec.map (CommRingCat.ofHom
        (algebraMap Γ(W, U) (ReesAdjoin K d ⟨U, hU⟩)))).base y := this
    rw [h']
    rfl
  have hKP : K.ideal ⟨U, hU⟩ ≤ (hU.isoSpec.hom.base z).asIdeal := by
    intro f hf
    rw [mem_asIdeal_isoSpec_iff hU z f, hz]
    have h0 := (Scheme.IdealSheafData.mem_support_iff_of_mem (I := K) (U := ⟨U, hU⟩) hxU).1 hK
    exact (Scheme.mem_zeroLocus_iff _ _ _).1 h0 f hf
  haveI : (hU.isoSpec.hom.base z).asIdeal.IsPrime := (hU.isoSpec.hom.base z).isPrime
  have hcP : c ∈ (hU.isoSpec.hom.base z).asIdeal :=
    weightedSectionIdeal_le_prime K d ⟨U, hU⟩ e he _ hKP hc
  exact hcq ((hP c).1 hcP)

/-- A point off the boundary of the blow-up lies over a point off the boundary, and off the
exceptional divisor. -/
private lemma notMem_support_boundary {X X' : Scheme.{u}} (DX : X.IdealSheafData) (σ : X' ⟶ X)
    (s : Γ(X', ⊤)) {ζ : X'}
    (hζ : ζ ∉ (DX.comap σ ⊓ Scheme.IdealSheafData.ofIdealTop (Ideal.span {s})).radical.support) :
    σ.base ζ ∉ DX.support ∧ ζ ∈ X'.basicOpen s := by
  rw [Scheme.IdealSheafData.support_radical] at hζ
  constructor
  · intro h
    apply hζ
    have : ζ ∈ (DX.comap σ).support := by
      rw [Scheme.IdealSheafData.support_comap]; exact h
    exact Scheme.IdealSheafData.support_antitone inf_le_left this
  · by_contra hb
    apply hζ
    refine Scheme.IdealSheafData.support_antitone inf_le_right ?_
    obtain ⟨V, hV, hζV, -⟩ :=
      exists_isAffineOpen_mem_and_subset (x := ζ) (U := (⊤ : X'.Opens)) trivial
    rw [Scheme.IdealSheafData.mem_support_iff_of_mem (U := ⟨V, hV⟩) hζV, Scheme.mem_zeroLocus_iff]
    intro f hf
    rw [SetLike.mem_coe, Scheme.IdealSheafData.ofIdealTop_ideal, Ideal.map_span,
      Set.image_singleton, Ideal.mem_span_singleton'] at hf
    obtain ⟨a, rfl⟩ := hf
    intro hmem
    rw [Scheme.basicOpen_mul] at hmem
    have h2 := hmem.2
    rw [Scheme.basicOpen_res] at h2
    exact hb h2.2

end Blowup

section Torus

section Generic

variable {C : Type*} [Category C] [CartesianMonoidalCategory C] {T U X : C} [MonObj T] [ModObj T X]

private lemma equivariant_elem (j : U ⊗ T ⟶ X)
    (h : T ◁ j ≫ ModObj.smul (M := T) (X := X) =
      lift (snd T (U ⊗ T) ≫ fst U T) (T ◁ snd U T ≫ MonObj.mul) ≫ j)
    {Z : C} (z : Z ⟶ T) (y : Z ⟶ U ⊗ T) :
    lift z (y ≫ j) ≫ ModObj.smul (M := T) (X := X) =
      lift (y ≫ fst U T) (z * (y ≫ snd U T)) ≫ j := by
  have e1 : lift z (y ≫ j) = lift z y ≫ T ◁ j := by
    apply CartesianMonoidalCategory.hom_ext <;> simp
  have e2 : lift z y ≫ lift (snd T (U ⊗ T) ≫ fst U T) (T ◁ snd U T ≫ MonObj.mul) =
      lift (y ≫ fst U T) (z * (y ≫ snd U T)) := by
    apply CartesianMonoidalCategory.hom_ext
    · simp
    · simp [Hom.mul_def]
  rw [e1, Category.assoc, h, ← Category.assoc, e2]

end Generic

section Support

variable {k : Type u} [Field k] {Tg U XO : Over (Spec (.of k))} [MonObj Tg]

/-- The section `u ↦ (u, 1)` of the projection `U ⊗ T ⟶ U`. -/
private noncomputable abbrev secU (Tg U : Over (Spec (.of k))) [MonObj Tg] : U ⟶ U ⊗ Tg :=
  lift (𝟙 U) (toUnit U ≫ MonObj.one)

private lemma secU_snd : secU Tg U ≫ snd U Tg = toUnit U ≫ MonObj.one := by simp

/-- A closed subset of `X` stable under the action of `T` is the preimage of its restriction to
the slice `U × {1}`. -/
private lemma mem_support_iff_sec (act : ModObj Tg XO) (j : U ⊗ Tg ⟶ XO)
    (hj : ∀ {Z : Over (Spec (.of k))} (z : Z ⟶ Tg) (y : Z ⟶ U ⊗ Tg),
      lift z (y ≫ j) ≫ act.smul = lift (y ≫ fst U Tg) (z * (y ≫ snd U Tg)) ≫ j)
    (K : XO.left.IdealSheafData)
    (hK : K.comap act.smul.left = K.comap (snd Tg XO).left) (y : (U ⊗ Tg).left) :
    j.left.base y ∈ K.support ↔
      j.left.base ((fst U Tg ≫ secU Tg U).left.base y) ∈ K.support := by
  have h1 := hj (snd U Tg) (fst U Tg ≫ secU Tg U)
  have e1 : (fst U Tg ≫ secU Tg U) ≫ fst U Tg = fst U Tg := by simp
  have e2 : (fst U Tg ≫ secU Tg U) ≫ snd U Tg = 1 := by
    rw [Category.assoc, secU_snd, Hom.one_def, ← Category.assoc]
    congr 1
  rw [e1, e2, mul_one] at h1
  have e3 : lift (fst U Tg) (snd U Tg) = 𝟙 _ := by
    apply CartesianMonoidalCategory.hom_ext <;> simp
  rw [e3, Category.id_comp] at h1
  have hsnd := lift_snd (snd U Tg) ((fst U Tg ≫ secU Tg U) ≫ j)
  generalize lift (snd U Tg) ((fst U Tg ≫ secU Tg U) ≫ j) = w at h1 hsnd
  have p1 : j.left.base y = act.smul.left.base (w.left.base y) :=
    congrArg (fun F => F.left.base y) h1.symm
  have p2 : j.left.base ((fst U Tg ≫ secU Tg U).left.base y) =
      (snd Tg XO).left.base (w.left.base y) :=
    (congrArg (fun F => F.left.base y) hsnd).symm
  have mc : ∀ {A B : Scheme.{u}} (I : B.IdealSheafData) (f : A ⟶ B) (x : A),
      x ∈ (I.comap f).support ↔ f.base x ∈ I.support := by
    intro A B I f x
    rw [Scheme.IdealSheafData.support_comap]
    rfl
  have a1 := mc K act.smul.left (w.left.base y)
  have a2 := mc K (snd Tg XO).left (w.left.base y)
  rw [p1, p2, ← a1, ← a2, hK]

end Support

section Final

variable {k : Type u} [Field k] {B W : Scheme.{u}} {sB : B ⟶ Spec (.of k)} {DB : Mori.Divisor B}
  {f : W ⟶ B} {DW : W.IdealSheafData}

/-- The torus `T_n`. -/
private noncomputable abbrev torus (k : Type u) [Field k] (n : ℕ) : Mon (Over (Spec (.of k))) :=
  Nat.rec (motive := fun _ ↦ Mon (Over (Spec (.of k)))) (𝟙_ _)
    (fun _ G ↦ G ⊗ Mon.mk ((Spec (.of k[T;T⁻¹])).asOver (Spec (.of k)))) n

/-- The composite `σ_{n,0}`. -/
private noncomputable def piOf {n : ℕ} {X : Scheme.{u}} {fX : X ⟶ B} {DX : X.IdealSheafData}
    {act : ModObj (torus k n).X (Over.mk (fX ≫ sB))}
    {s : Fin n → Γ(X, ⊤)} (S : CobordantSequence sB DB f DW n X fX DX act s) : X ⟶ W :=
  CobordantSequence.rec (motive := fun _ X _ _ _ _ _ ↦ X ⟶ W)
      (fun _ ↦ 𝟙 W) (fun {_ _ _ _ _ _} _ _ _ _ _ _ {_} σ _ _ _ _ _ _ _ ih ↦ σ ≫ ih) S

/-- The composite together with the union of the images of the centres. -/
private noncomputable def recPair {n : ℕ} {X : Scheme.{u}} {fX : X ⟶ B} {DX : X.IdealSheafData}
    {act : ModObj (torus k n).X (Over.mk (fX ≫ sB))}
    {s : Fin n → Γ(X, ⊤)} (S : CobordantSequence sB DB f DW n X fX DX act s) :
    (X ⟶ W) × Set W :=
  CobordantSequence.rec (motive := fun _ Y _ _ _ _ _ ↦ (Y ⟶ W) × Set W)
    (fun _ ↦ (𝟙 W, ∅))
    (fun {_ _ _ _ _ _} _ K _ _ _ _ {_} σ _ _ _ _ _ _ _ ih ↦
      (σ ≫ ih.1, ih.2 ∪ ih.1.base '' (K.support : Set _))) S

private lemma recPair_eq {n : ℕ} {X : Scheme.{u}} {fX : X ⟶ B} {DX : X.IdealSheafData}
    {act : ModObj (torus k n).X (Over.mk (fX ≫ sB))}
    {s : Fin n → Γ(X, ⊤)} (S : CobordantSequence sB DB f DW n X fX DX act s) :
    recPair S = (piOf S, S.untouchedLocusᶜ) := by
  induction S with
  | nil hW =>
    ext1
    · rfl
    · simp only [recPair, CobordantSequence.untouchedLocus, compl_compl]
  | snoc S K d hK a b σ s act' c d' e g h ih =>
    show (σ ≫ (recPair S).1, (recPair S).2 ∪ (recPair S).1.base '' (K.support : Set _)) = _
    rw [ih]
    ext1
    · rfl
    · show _ = (((recPair S).2 ∪ (recPair S).1.base '' (K.support : Set _))ᶜ)ᶜ
      rw [ih]
      simp only [compl_compl]

/-- Over the untouched locus, a point outside the centre has no other point of the centre in its
fibre of `σ_{n,0}`, since the centre is stable under the torus. -/
private lemma notMem_image_of_notMem {n : ℕ} {X : Scheme.{u}} {fX : X ⟶ B}
    {DX : X.IdealSheafData} {act : ModObj (torus k n).X (Over.mk (fX ≫ sB))}
    {s : Fin n → Γ(X, ⊤)} (S : CobordantSequence sB DB f DW n X fX DX act s)
    (K : X.IdealSheafData) (hK : K.comap act.smul.left = K.comap (snd _ (Over.mk (fX ≫ sB))).left)
    {x : X} (hx : x ∉ K.support) (hxU : (piOf S).base x ∈ S.untouchedLocus) :
    (piOf S).base x ∉ (piOf S).base '' (K.support : Set X) := by
  rintro ⟨y, hy, hyx⟩
  obtain ⟨hU, j, h1, h2, h3, h4⟩ :=
    CobordantSequence.exists_isOpenImmersion_untouchedLocus_tensor S
  letI := act
  have hj := fun {Z : Over (Spec (.of k))} (z : Z ⟶ (torus k n).X)
      (y : Z ⟶ Over.mk ((Scheme.Opens.ι (X := W) ⟨S.untouchedLocus, hU⟩) ≫ f ≫ sB) ⊗
        (torus k n).X) => equivariant_elem j h4 z y
  have hmem := mem_support_iff_sec act j hj K hK
  have hr : ∀ w : X, (piOf S).base w ∈ S.untouchedLocus → w ∈ Set.range j.left.base := by
    intro w hw
    rw [h2]; exact hw
  obtain ⟨x₀, rfl⟩ := hr x hxU
  obtain ⟨y₀, rfl⟩ := hr y (by rw [hyx]; exact hxU)
  have hι : ∀ z : (Over.mk ((Scheme.Opens.ι (X := W) ⟨S.untouchedLocus, hU⟩) ≫ f ≫ sB) ⊗
      (torus k n).X).left, (piOf S).base (j.left.base z) =
      (Scheme.Opens.ι (X := W) ⟨S.untouchedLocus, hU⟩).base
        ((fst _ (torus k n).X).left.base z) :=
    fun z => congrArg (fun F => F.base z) h3
  have hf : (fst _ (torus k n).X).left.base y₀ = (fst _ (torus k n).X).left.base x₀ := by
    apply (Scheme.Opens.ι (X := W) ⟨S.untouchedLocus, hU⟩).isOpenEmbedding.injective
    rw [← hι, ← hι, hyx]
  apply hx
  rw [hmem x₀]
  have hy' := (hmem y₀).1 hy
  convert hy' using 2
  show (secU (torus k n).X _).left.base ((fst _ (torus k n).X).left.base x₀) =
    (secU (torus k n).X _).left.base ((fst _ (torus k n).X).left.base y₀)
  rw [hf]

/-- A point of `X` off the boundary `D_X` maps into the untouched locus under `σ_{n,0}`. -/
private theorem main {n : ℕ} {X : Scheme.{u}} {fX : X ⟶ B} {DX : X.IdealSheafData}
    {act : ModObj (torus k n).X (Over.mk (fX ≫ sB))} {s : Fin n → Γ(X, ⊤)}
    (S : CobordantSequence sB DB f DW n X fX DX act s) :
    ∀ ζ : X, ζ ∉ DX.support → (piOf S).base ζ ∈ S.untouchedLocus := by
  induction S with
  | nil hW =>
    intro ζ _
    have : (CobordantSequence.nil (sB := sB) (DB := DB) (f := f) (DW := DW) hW).untouchedLocus =
        Set.univ := by
      simp only [CobordantSequence.untouchedLocus]
      exact Set.compl_empty
    rw [this]; trivial
  | @snoc n X fX DX act s₀ S K d hK comap_K comap_wsi X' σ s act' hcb smul_comp_σ smul_s hX'
      hact' ih =>
    intro ζ hζ
    obtain ⟨hσ1, hσ2⟩ := notMem_support_boundary DX σ s hζ
    have hih := ih (σ.base ζ) hσ1
    obtain ⟨inst, -, hcb''⟩ := hcb
    letI := inst
    have hnotK : σ.base ζ ∉ K.support := blowup_base_notMem_support hcb'' hσ2
    have hC := notMem_image_of_notMem S K comap_K hnotK hih
    have hr := recPair_eq S
    have e1 : (recPair S).1 = piOf S := by rw [hr]
    have e2 : (recPair S).2 = S.untouchedLocusᶜ := by rw [hr]
    show (piOf S).base (σ.base ζ) ∈
      ((recPair S).2 ∪ (recPair S).1.base '' (K.support : Set X))ᶜ
    rw [e1, e2, Set.compl_union, compl_compl]
    exact ⟨hih, hC⟩

end Final

end Torus

/-- **Points off the boundary are untouched.** Let `S` be a cobordant sequence on `W = W_0`
ending at `W_n = X` with boundary `D_X`, and let `σ_{n,0} : X ⟶ W` be the composite of its
blow-ups. If `ζ ∈ X` does not lie on `D_X` (e.g. `ζ` is the generic point of an irreducible
closed subset of `X` not contained in `D_X`), then `σ_{n,0}(ζ)` lies in the untouched locus
of `S`. -/
@[mmp "lem_tzn1_qt_generic_untouched"]
public theorem CobordantSequence.base_mem_untouchedLocus_of_notMem_support {k : Type u}
    [Field k] {B W : Scheme.{u}} {sB : B ⟶ Spec (.of k)} {DB : Mori.Divisor B} {f : W ⟶ B}
    {DW : W.IdealSheafData} {n : ℕ} {X : Scheme.{u}} {fX : X ⟶ B} {DX : X.IdealSheafData}
    {act : ModObj (Nat.rec (motive := fun _ ↦ Mon (Over (Spec (.of k)))) (𝟙_ _)
      (fun _ G ↦ G ⊗ Mon.mk ((Spec (.of k[T;T⁻¹])).asOver (Spec (.of k)))) n).X
      (Over.mk (fX ≫ sB))}
    {s : Fin n → Γ(X, ⊤)} (S : CobordantSequence sB DB f DW n X fX DX act s)
    {ζ : X} (hζ : ζ ∉ DX.support) :
    (CobordantSequence.rec (motive := fun _ X _ _ _ _ _ ↦ X ⟶ W)
      (fun _ ↦ 𝟙 W) (fun {_ _ _ _ _ _} _ _ _ _ _ _ {_} σ _ _ _ _ _ _ _ ih ↦ σ ≫ ih) S :
        X ⟶ W).base ζ ∈ S.untouchedLocus :=
  main S ζ hζ

end MMP

end
