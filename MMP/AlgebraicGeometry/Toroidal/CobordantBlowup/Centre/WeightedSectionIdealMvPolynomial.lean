module
public import MMP.AlgebraicGeometry.Toroidal.CobordantBlowup.Centre.WeightedSectionIdealCompare
public import MMP.AlgebraicGeometry.Toroidal.CobordantBlowup.Centre.WeightedSectionIdealFiltration
public import MMP.AlgebraicGeometry.Toroidal.CobordantBlowup.Centre.WeightedSectionIdealSmoothPullback

/-!
# Ideals of sections of a centre in polynomial variables

Let `R₀` be a commutative ring, `N₀ ⊆ R₀` an ideal, `d ≥ 1`, and `R₁ = R₀[z_1, …, z_k]` a
polynomial ring in finitely many variables. Put `Z = (z_1, …, z_k)` and
`K₁ = (z_1^d, …, z_k^d) + N₀ R₁`. Then for every `e ≥ 0` the ideal of sections of weight `e` of
`K₁^{1/d}` splits along the variables:
`J_e(K₁, d) = ∑_{j=0}^{e} J_j(N₀, d) R₁ · Z^{e-j}`.

The inclusion `⊇` follows from `weightedSectionIdeal_comap_of_smooth` applied to `J_j(N₀, d)`, from
`weightedSectionIdeal_le_of_le_weightedSectionIdeal`, and from the multiplicativity of the
filtration `J_•(K₁, d)` (`weightedSectionIdeal_mul_le_and_antitone`), since each `z_i` lies in
`J_1(K₁, d)`. For `⊆` the substitution `z_i ↦ z_i s` extends to a ring endomorphism of `R₁[s, s⁻¹]`
which maps `R₁[s, K₁ s^{-d}]` into `R₁[s, N₀R₁ s^{-d}]`, because `z_i^d s^{-d} ↦ z_i^d`. It
therefore carries an element `g s^{-e}` integral over the first algebra to an element integral over
the second, and reading off the coefficient of `s^{-(e - m)}` shows, by
`weightedSectionIdeal_comap_of_smooth` applied to `J_{e-m}(N₀, d)`, that the part of `g` of total
degree `m` has all its coefficients `c_α` in `J_{e - m}(N₀, d)`.

## Main results

* `weightedSectionIdeal_mvPolynomial`: `J_e(K₁, d) = ∑_{j=0}^{e} J_j(N₀, d) R₁ · Z^{e-j}`.

## Implementation notes

* The ideals are ideal sheaves on the affine schemes `Spec R₀` and `Spec R₁`, which correspond to
  ideals of `R₀` and `R₁` under `AlgebraicGeometry.Scheme.IdealSheafData.equivOfIsAffine`. The
  extension `N₀ R₁` is the pullback `AlgebraicGeometry.Scheme.IdealSheafData.comap` along the
  morphism `Spec R₁ ⟶ Spec R₀`, and the ideals `Z` and `(z_1^d, …, z_k^d)` are given by
  `AlgebraicGeometry.Scheme.IdealSheafData.ofIdealTop` from global sections.
* The variables are indexed by an arbitrary finite type `σ`. Sums of ideal sheaves are their
  suprema.
* Włodarczyk assumes `R₀` noetherian and a `ℂ`-algebra; the statement and its proof do not use
  these hypotheses.

## References

* [J. Włodarczyk, *Functorial resolution except for toroidal locus. Toroidal compactification*]
* [I. Swanson, C. Huneke, *Integral closure of ideals, rings, and modules*, London Math. Soc.
  Lecture Note Ser. 336]
-/

public section

open CategoryTheory AlgebraicGeometry MvPolynomial

universe u

namespace MMP

section Substitution

open LaurentPolynomial

variable {σ R B : Type*} [CommRing R] [CommRing B]

private lemma prod_T {ι : Type*} (s : Finset ι) (n : ι → ℤ) :
    ∏ i ∈ s, (T (n i) : B[T;T⁻¹]) = T (∑ i ∈ s, n i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih => rw [Finset.prod_insert ha, Finset.sum_insert ha, ih, T_add]

private lemma coeff_C_mul_T' (a : B) (n m : ℤ) :
    (LaurentPolynomial.C a * T n).coeff m = if m = n then a else 0 := by
  rw [← single_eq_C_mul_T, AddMonoidAlgebra.coeff_single]
  simp [Finsupp.single_apply, eq_comm]

private lemma coeff_add' (f g : B[T;T⁻¹]) (n : ℤ) :
    (f + g).coeff n = f.coeff n + g.coeff n := by
  simp [AddMonoidAlgebra.coeff_add]

private lemma coeff_mul_C_mul_T (a : B) (n m : ℤ) (f : B[T;T⁻¹]) :
    (f * (LaurentPolynomial.C a * T n)).coeff m = f.coeff (m - n) * a := by
  rw [← single_eq_C_mul_T]
  exact AddMonoidAlgebra.coeff_mul_single_eq_coeff_mul (m₂ := m - n) (by intro m' _; omega)

/-- The ring homomorphism `R[z_i] → B[s, s⁻¹]` sending `z_i` to `z_i s`. -/
private noncomputable def phi (f : R →+* B) (z : σ → B) : MvPolynomial σ R →+* B[T;T⁻¹] :=
  MvPolynomial.eval₂Hom ((LaurentPolynomial.C : B →+* B[T;T⁻¹]).comp f)
    (fun i => LaurentPolynomial.C (z i) * T 1)

private lemma phi_monomial (f : R →+* B) (z : σ → B) (α : σ →₀ ℕ) (c : R) :
    phi f z (MvPolynomial.monomial α c) =
      LaurentPolynomial.C (f c * α.prod fun i k => z i ^ k) * T ((Finsupp.degree α : ℕ) : ℤ) := by
  rw [phi, MvPolynomial.coe_eval₂Hom, MvPolynomial.eval₂_monomial]
  have : (α.prod fun i k => (LaurentPolynomial.C (z i) * T 1 : B[T;T⁻¹]) ^ k) =
      LaurentPolynomial.C (α.prod fun i k => z i ^ k) * T ((Finsupp.degree α : ℕ) : ℤ) := by
    simp only [Finsupp.prod, mul_pow, ← map_pow, T_pow, one_mul]
    rw [Finset.prod_mul_distrib, ← map_prod, prod_T]
    congr 2
    rw [Finsupp.degree_apply, Nat.cast_sum]
    simp
  rw [this]
  simp only [RingHom.comp_apply, map_mul]
  ring

private lemma phi_coeff_natCast (f : R →+* B) (z : σ → B) (p : MvPolynomial σ R) (m : ℕ) :
    (phi f z p).coeff (m : ℤ) =
      MvPolynomial.eval₂Hom f z (MvPolynomial.homogeneousComponent m p) := by
  induction p using MvPolynomial.induction_on' with
  | monomial α c =>
    rw [phi_monomial, coeff_C_mul_T']
    rw [MvPolynomial.homogeneousComponent_of_mem
      ((MvPolynomial.mem_homogeneousSubmodule _ _).2 (MvPolynomial.isHomogeneous_monomial c rfl))]
    by_cases h : Finsupp.degree α = m
    · subst h
      simp [MvPolynomial.eval₂_monomial]
    · rw [if_neg (by simpa using Ne.symm h)]
      rw [if_neg (Ne.symm h)]
      simp
  | add p q hp hq =>
    rw [map_add, map_add, map_add, coeff_add', hp, hq]

private noncomputable def tMonoidHom : Multiplicative ℤ →* B[T;T⁻¹] where
  toFun n := T (Multiplicative.toAdd n)
  map_one' := by simp
  map_mul' a b := by rw [toAdd_mul, T_add]

/-- The extension of a ring homomorphism `B → B[s, s⁻¹]` to `B[s, s⁻¹]` fixing `s`. -/
private noncomputable def substHom (φ : B →+* B[T;T⁻¹]) : B[T;T⁻¹] →+* B[T;T⁻¹] :=
  AddMonoidAlgebra.liftNCRingHom φ tMonoidHom (fun _ _ => Commute.all _ _)

private lemma substHom_C_mul_T (φ : B →+* B[T;T⁻¹]) (b : B) (n : ℤ) :
    substHom φ (LaurentPolynomial.C b * T n) = φ b * T n := by
  rw [← single_eq_C_mul_T, substHom, AddMonoidAlgebra.liftNCRingHom_single]
  rfl

/-- The generators of the algebra `B[s, I s^{-d}]`. -/
private abbrev reesGens (I : Ideal B) (d : ℕ) : Set B[T;T⁻¹] :=
  insert (T 1) ((fun k ↦ LaurentPolynomial.C k * T (-(d : ℤ))) '' (I : Set B))

private lemma C_mem_adjoin (I : Ideal B) (d : ℕ) (b : B) :
    (LaurentPolynomial.C b : B[T;T⁻¹]) ∈ Algebra.adjoin B (reesGens I d) :=
  Subalgebra.algebraMap_mem (Algebra.adjoin B (reesGens I d)) b

private lemma T_one_mem_adjoin (I : Ideal B) (d : ℕ) :
    (T 1 : B[T;T⁻¹]) ∈ Algebra.adjoin B (reesGens I d) :=
  Algebra.subset_adjoin (Set.mem_insert _ _)

private lemma isIntegral_C_mul_T_neg_of_mem (I : Ideal B) (d : ℕ) {g : B} (hg : g ∈ I) :
    IsIntegral (Algebra.adjoin B (reesGens I d)) (LaurentPolynomial.C g * T (-(d : ℤ))) :=
  isIntegral_algebraMap (R := Algebra.adjoin B (reesGens I d))
    (x := ⟨LaurentPolynomial.C g * T (-(d : ℤ)),
      Algebra.subset_adjoin (Set.mem_insert_of_mem _ ⟨g, hg, rfl⟩)⟩)

private lemma phi_mem (f : R →+* B) (z : σ → B) (I : Ideal B) (d : ℕ) (p : MvPolynomial σ R) :
    phi f z p ∈ Algebra.adjoin B (reesGens I d) := by
  induction p using MvPolynomial.induction_on with
  | C a =>
    have : phi f z (MvPolynomial.C a) = LaurentPolynomial.C (f a) := by
      simp [phi]
    rw [this]; exact C_mem_adjoin I d _
  | add p q hp hq => rw [map_add]; exact add_mem hp hq
  | mul_X p i hp =>
    have : phi f z (p * MvPolynomial.X i) = phi f z p * (LaurentPolynomial.C (z i) * T 1) := by
      simp [phi]
    rw [this]
    exact mul_mem hp (mul_mem (C_mem_adjoin I d _) (T_one_mem_adjoin I d))

section WithBij

variable (f : R →+* B) (z : σ → B) (hz : Function.Bijective (MvPolynomial.eval₂Hom f z))

/-- The ring isomorphism `R[z_i] ≃ B` when the `z_i` are polynomial variables over `R`. -/
private noncomputable def bijEquiv : MvPolynomial σ R ≃+* B :=
  RingEquiv.ofBijective _ hz

private lemma bijEquiv_apply (p : MvPolynomial σ R) :
    bijEquiv f z hz p = MvPolynomial.eval₂Hom f z p := rfl

private lemma bijEquiv_symm_z (i : σ) : (bijEquiv f z hz).symm (z i) = MvPolynomial.X i := by
  rw [RingEquiv.symm_apply_eq, bijEquiv_apply]
  simp

private lemma bijEquiv_symm_f (c : R) : (bijEquiv f z hz).symm (f c) = MvPolynomial.C c := by
  rw [RingEquiv.symm_apply_eq, bijEquiv_apply]
  simp

private lemma eq_sum_f_coeff_mul_prod (g : B) :
    g = ∑ α ∈ ((bijEquiv f z hz).symm g).support,
      f (((bijEquiv f z hz).symm g).coeff α) * α.prod fun i k => z i ^ k := by
  set p := (bijEquiv f z hz).symm g
  calc g = bijEquiv f z hz p := ((bijEquiv f z hz).apply_symm_apply g).symm
    _ = bijEquiv f z hz (∑ α ∈ p.support, MvPolynomial.monomial α (p.coeff α)) := by
      rw [← MvPolynomial.as_sum]
    _ = _ := by
      rw [map_sum]
      refine Finset.sum_congr rfl fun α _ => ?_
      rw [bijEquiv_apply, MvPolynomial.coe_eval₂Hom, MvPolynomial.eval₂_monomial]

private noncomputable def phiB : B →+* B[T;T⁻¹] :=
  (phi f z).comp (bijEquiv f z hz).symm.toRingHom

private lemma phiB_mem (I : Ideal B) (d : ℕ) (b : B) :
    phiB f z hz b ∈ Algebra.adjoin B (reesGens I d) :=
  phi_mem f z I d _

private lemma phiB_z (i : σ) : phiB f z hz (z i) = LaurentPolynomial.C (z i) * T 1 := by
  simp [phiB, bijEquiv_symm_z, phi]

private lemma phiB_f (c : R) : phiB f z hz (f c) = LaurentPolynomial.C (f c) := by
  simp [phiB, bijEquiv_symm_f, phi]

private lemma subst_mem {K₁ I₂ : Ideal B} (d : ℕ)
    (hK : ∀ k ∈ K₁, phiB f z hz k * T (-(d : ℤ)) ∈ Algebra.adjoin B (reesGens I₂ d))
    (x : B[T;T⁻¹]) (hx : x ∈ Algebra.adjoin B (reesGens K₁ d)) :
    substHom (phiB f z hz) x ∈ Algebra.adjoin B (reesGens I₂ d) := by
  induction hx using Algebra.adjoin_induction with
  | mem x hx =>
    rcases hx with rfl | ⟨k, hk, rfl⟩
    · have : (T 1 : B[T;T⁻¹]) = LaurentPolynomial.C 1 * T 1 := by simp
      rw [this, substHom_C_mul_T, map_one, one_mul]
      exact T_one_mem_adjoin I₂ d
    · rw [substHom_C_mul_T]
      exact hK k hk
  | algebraMap r =>
    have : algebraMap B B[T;T⁻¹] r = LaurentPolynomial.C r * T 0 := by
      rw [T_zero, mul_one]; rfl
    rw [this, substHom_C_mul_T, T_zero, mul_one]
    exact phiB_mem f z hz I₂ d r
  | add x y _ _ hx hy => rw [map_add]; exact add_mem hx hy
  | mul x y _ _ hx hy => rw [map_mul]; exact mul_mem hx hy

private lemma hK_holds (I : Ideal R) (d : ℕ) :
    ∀ k ∈ Ideal.span (Set.range fun i => z i ^ d) ⊔ I.map f,
      phiB f z hz k * T (-(d : ℤ)) ∈ Algebra.adjoin B (reesGens (I.map f) d) := by
  set W := Algebra.adjoin B (reesGens (I.map f) d)
  let Q : Ideal B :=
    { carrier := {k | phiB f z hz k * T (-(d : ℤ)) ∈ W}
      add_mem' := fun {a b} ha hb => by
        simp only [Set.mem_setOf_eq, map_add, add_mul]
        exact add_mem ha hb
      zero_mem' := by simp
      smul_mem' := fun c x hx => by
        simp only [Set.mem_setOf_eq, smul_eq_mul, map_mul, mul_assoc] at hx ⊢
        exact mul_mem (phiB_mem f z hz _ d c) hx }
  have hle : Ideal.span (Set.range fun i => z i ^ d) ⊔ I.map f ≤ Q := by
    refine sup_le (Ideal.span_le.2 ?_) ?_
    · rintro _ ⟨i, rfl⟩
      show phiB f z hz (z i ^ d) * T (-(d : ℤ)) ∈ W
      rw [map_pow, phiB_z, mul_pow, ← map_pow, T_pow, mul_assoc, ← T_add]
      have h0 : (d : ℤ) * 1 + -(d : ℤ) = 0 := by ring
      rw [h0, T_zero, mul_one]
      exact C_mem_adjoin (I.map f) d (z i ^ d)
    · rw [Ideal.map_le_iff_le_comap]
      intro c hc
      show phiB f z hz (f c) * T (-(d : ℤ)) ∈ W
      rw [phiB_f]
      exact Algebra.subset_adjoin (Set.mem_insert_of_mem _ ⟨f c, Ideal.mem_map_of_mem f hc, rfl⟩)
  exact fun k hk => hle hk

/-- The homogeneous coefficients of a section of `J_e(K₁, d)` lie in `J_{e - |α|}(I, d)`. -/
private lemma coeff_mem_of_isIntegral (d : ℕ) (I : Ideal R) (JR : ℤ → Ideal R) (JB : ℤ → Ideal B)
    (hJ : ∀ F : B[T;T⁻¹], IsIntegral (Algebra.adjoin B (reesGens (I.map f) d)) F →
      ∀ e' : ℤ, F.coeff (-e') ∈ JB e')
    (hJmap : ∀ e', JB e' = (JR e').map f) (e : ℤ) (g : B)
    (hg : IsIntegral (Algebra.adjoin B
      (reesGens (Ideal.span (Set.range fun i => z i ^ d) ⊔ I.map f) d))
      (LaurentPolynomial.C g * T (-e))) (α : σ →₀ ℕ) :
    ((bijEquiv f z hz).symm g).coeff α ∈ JR (e - ((Finsupp.degree α : ℕ) : ℤ)) := by
  set W₁ := Algebra.adjoin B
    (reesGens (Ideal.span (Set.range fun i => z i ^ d) ⊔ I.map f) d) with hW₁
  set W₂ := Algebra.adjoin B (reesGens (I.map f) d) with hW₂
  have hmem : ∀ x : W₁, substHom (phiB f z hz) x.1 ∈ W₂ := fun x =>
    subst_mem f z hz d (hK_holds f z hz I d) x.1 x.2
  let α' : W₁ →+* W₂ := RingHom.codRestrict ((substHom (phiB f z hz)).comp
    (W₁.val : W₁ →+* B[T;T⁻¹])) W₂ hmem
  have hint : IsIntegral W₂ (substHom (phiB f z hz) (LaurentPolynomial.C g * T (-e))) :=
    IsIntegral.map_of_comp_eq α' (substHom (phiB f z hz)) (RingHom.ext fun p => rfl) hg
  rw [substHom_C_mul_T] at hint
  have h1 := hJ _ hint (e - (Finsupp.degree α : ℕ))
  have h2 : (phiB f z hz g * T (-e)).coeff (-(e - ((Finsupp.degree α : ℕ) : ℤ))) =
      (phiB f z hz g).coeff ((Finsupp.degree α : ℕ) : ℤ) := by
    have : (T (-e) : B[T;T⁻¹]) = LaurentPolynomial.C 1 * T (-e) := by simp
    rw [this, coeff_mul_C_mul_T, mul_one]
    congr 1
    ring
  rw [h2] at h1
  have h3 : (phiB f z hz g).coeff ((Finsupp.degree α : ℕ) : ℤ) =
      bijEquiv f z hz (MvPolynomial.homogeneousComponent (Finsupp.degree α)
        ((bijEquiv f z hz).symm g)) := by
    rw [phiB, RingHom.comp_apply]
    exact phi_coeff_natCast f z _ _
  rw [h3, hJmap] at h1
  have hf : f = ((bijEquiv f z hz : MvPolynomial σ R ≃+* B) : MvPolynomial σ R →+* B).comp
      MvPolynomial.C := by
    ext c <;> simp [bijEquiv_apply]
  have hmap : ∀ J : Ideal R, J.map f =
      Ideal.map (bijEquiv f z hz) (J.map (MvPolynomial.C : R →+* MvPolynomial σ R)) := by
    intro J
    rw [show Ideal.map (bijEquiv f z hz) (J.map (MvPolynomial.C : R →+* MvPolynomial σ R)) =
      Ideal.map ((bijEquiv f z hz : MvPolynomial σ R ≃+* B) : MvPolynomial σ R →+* B)
        (J.map (MvPolynomial.C : R →+* MvPolynomial σ R)) from rfl, Ideal.map_map, ← hf]
  rw [hmap, Ideal.mem_map_of_equiv] at h1
  obtain ⟨x, hx, hx2⟩ := h1
  have hx3 : x = MvPolynomial.homogeneousComponent (Finsupp.degree α)
      ((bijEquiv f z hz).symm g) := (bijEquiv f z hz).injective hx2
  rw [hx3] at hx
  have := MvPolynomial.mem_map_C_iff.1 hx α
  rwa [MvPolynomial.coeff_homogeneousComponent, if_pos rfl] at this

end WithBij

/-- A product of the variables `z_i` of total degree `m` lies in `Z ^ m`. -/
private lemma prod_mem_pow_span (z : σ → B) (α : σ →₀ ℕ) :
    (α.prod fun i k => z i ^ k) ∈ (Ideal.span (Set.range z)) ^ (Finsupp.degree α) := by
  rw [Finsupp.degree_apply, ← Finset.prod_pow_eq_pow_sum]
  exact Ideal.prod_mem_prod fun i _ =>
    Ideal.pow_mem_pow (Ideal.subset_span (Set.mem_range_self i)) _

end Substitution

section SheafAux

open LaurentPolynomial

/-- A section `g` of `J_e(K, d)` over an affine open `U` is exactly an element for which
`g s^{-e}` is integral over `Γ(X, U)[s, K(U) s^{-d}]`. -/
private lemma mem_ideal_iff_isIntegral {X : Scheme.{u}} (K : X.IdealSheafData) {d : ℕ} (hd : 0 < d)
    (U : X.affineOpens) (e : ℤ) (g : Γ(X, U)) :
    g ∈ (weightedSectionIdeal K d e).ideal U ↔
      IsIntegral (Algebra.adjoin Γ(X, U) (reesGens (K.ideal U) d))
        (LaurentPolynomial.C g * T (-e)) := by
  have h := integralClosure_adjoin_eq_weightedReesAlgebra K hd U
  refine ⟨fun hg => ?_, fun hg => ?_⟩
  · have hmem : (LaurentPolynomial.C g * T (-e) : Γ(X, U)[T;T⁻¹]) ∈
        weightedReesAlgebra K d U := by
      intro e'
      rw [coeff_C_mul_T']
      split_ifs with h'
      · obtain rfl : e' = e := by omega
        exact hg
      · exact zero_mem _
    exact (Set.ext_iff.1 h _).2 hmem
  · have := (Set.ext_iff.1 h _).1 hg e
    rwa [coeff_C_mul_T', if_pos rfl] at this

private lemma le_of_ideal_top_le {X : Scheme.{u}} [IsAffine X] {I J : X.IdealSheafData}
    (h : I.ideal ⟨⊤, isAffineOpen_top X⟩ ≤ J.ideal ⟨⊤, isAffineOpen_top X⟩) : I ≤ J := by
  rw [Scheme.IdealSheafData.le_def]
  intro U
  rw [← Scheme.IdealSheafData.map_ideal (I := I) (U := U) (V := ⟨⊤, isAffineOpen_top X⟩)
      (le_top : (U : X.Opens) ≤ ⊤),
    ← Scheme.IdealSheafData.map_ideal (I := J) (U := U) (V := ⟨⊤, isAffineOpen_top X⟩)
      (le_top : (U : X.Opens) ≤ ⊤)]
  exact Ideal.map_mono h

private lemma ideal_ofIdealTop_top {X : Scheme.{u}} [IsAffine X] (I : Ideal Γ(X, ⊤)) :
    (Scheme.IdealSheafData.ofIdealTop I).ideal ⟨⊤, isAffineOpen_top X⟩ = I := by
  rw [Scheme.IdealSheafData.ofIdealTop_ideal]
  simp

private lemma mem_ideal_weight_zero {X : Scheme.{u}} (K : X.IdealSheafData) {d : ℕ} (hd : 0 < d)
    (U : X.affineOpens) (g : Γ(X, U)) : g ∈ (weightedSectionIdeal K d 0).ideal U := by
  rw [mem_ideal_iff_isIntegral K hd U, neg_zero, T_zero, mul_one]
  exact isIntegral_algebraMap (R := Algebra.adjoin Γ(X, U) (reesGens (K.ideal U) d))
    (x := ⟨_, C_mem_adjoin _ d g⟩)

/-- An ideal sheaf `K` is contained in the sheaf of sections `J_d(K, d)`. -/
lemma le_weightedSectionIdeal_self {X : Scheme.{u}} (K : X.IdealSheafData) {d : ℕ} (hd : 0 < d) :
    K ≤ weightedSectionIdeal K d (d : ℤ) := by
  rw [Scheme.IdealSheafData.le_def]
  intro U g hg
  exact (mem_ideal_iff_isIntegral K hd U (d : ℤ) g).2 (isIntegral_C_mul_T_neg_of_mem _ d hg)

/-- If `Z ≤ J_1(K, d)`, then `Z ^ n ≤ J_n(K, d)` for all `n`. -/
lemma pow_le_weightedSectionIdeal_of_le {X : Scheme.{u}} (K Z : X.IdealSheafData) {d : ℕ} (hd : 0 < d)
    (hZ : Z ≤ weightedSectionIdeal K d 1) (n : ℕ) : Z ^ n ≤ weightedSectionIdeal K d (n : ℤ) := by
  induction n with
  | zero =>
    rw [pow_zero, Scheme.IdealSheafData.le_def]
    intro U g _
    exact mem_ideal_weight_zero K hd U g
  | succ n ih =>
    rw [pow_succ]
    calc Z ^ n * Z ≤ weightedSectionIdeal K d (n : ℤ) * weightedSectionIdeal K d 1 :=
          mul_le_mul' ih hZ
      _ ≤ weightedSectionIdeal K d ((n : ℤ) + 1) :=
          (weightedSectionIdeal_mul_le_and_antitone K d).1 _ _
      _ = weightedSectionIdeal K d ((n + 1 : ℕ) : ℤ) := by push_cast; rfl

/-- If every `z_i ^ d` lies in `K`, then the ideal `(z_i)` lies in `J_1(K, d)`. -/
lemma ofIdealTop_span_le_weightedSectionIdeal {X : Scheme.{u}} [IsAffine X] {ι : Type*}
    (K : X.IdealSheafData) {d : ℕ} (hd : 0 < d) (z : ι → Γ(X, ⊤))
    (hz : ∀ i, z i ^ d ∈ K.ideal ⟨⊤, isAffineOpen_top X⟩) :
    Scheme.IdealSheafData.ofIdealTop (Ideal.span (Set.range z)) ≤ weightedSectionIdeal K d 1 := by
  refine le_of_ideal_top_le ?_
  rw [ideal_ofIdealTop_top, Ideal.span_le]
  rintro _ ⟨i, rfl⟩
  show z i ∈ (weightedSectionIdeal K d 1).ideal ⟨⊤, isAffineOpen_top X⟩
  refine (mem_ideal_iff_isIntegral K hd ⟨⊤, isAffineOpen_top X⟩ 1 (z i)).2 ?_
  refine IsIntegral.of_pow hd ?_
  have : (LaurentPolynomial.C (z i) * LaurentPolynomial.T (-(1 : ℤ)) :
      LaurentPolynomial Γ(X, ⊤)) ^ d =
      LaurentPolynomial.C (z i ^ d) * LaurentPolynomial.T (-(d : ℤ)) := by
    rw [mul_pow, ← map_pow, LaurentPolynomial.T_pow]
    congr 2
    ring
  rw [this]
  exact isIntegral_C_mul_T_neg_of_mem _ d (hz i)

/-- The easy inclusion `∑ⱼ J_j(N₀, d) 𝒪_X · Z^{e-j} ≤ J_e(K, d)`, from `N₀ 𝒪_X ≤ J_d(K, d)` and
`Z ≤ J_1(K, d)`. -/
lemma sum_comap_mul_pow_le_weightedSectionIdeal {X Y : Scheme.{u}} (π : X ⟶ Y) [Smooth π]
    (N₀ : Y.IdealSheafData) (K Z : X.IdealSheafData) {d : ℕ} (hd : 0 < d) (e : ℕ)
    (hcmp : N₀.comap π ≤ weightedSectionIdeal K d (d : ℤ))
    (hZ : Z ≤ weightedSectionIdeal K d 1) :
    ∑ j ∈ Finset.range (e + 1), (weightedSectionIdeal N₀ d j).comap π * Z ^ (e - j) ≤
      weightedSectionIdeal K d e := by
  refine Finset.sum_induction _ (· ≤ weightedSectionIdeal K d (e : ℤ))
    (fun a b ha hb => sup_le ha hb) bot_le ?_
  intro j hj
  have hj' : j ≤ e := Nat.lt_succ_iff.1 (Finset.mem_range.1 hj)
  calc (weightedSectionIdeal N₀ d (j : ℤ)).comap π * Z ^ (e - j)
      = weightedSectionIdeal (N₀.comap π) d (j : ℤ) * Z ^ (e - j) := by
        rw [weightedSectionIdeal_comap_of_smooth π N₀ hd]
    _ ≤ weightedSectionIdeal K d (j : ℤ) * weightedSectionIdeal K d ((e - j : ℕ) : ℤ) :=
        mul_le_mul' (weightedSectionIdeal_le_of_le_weightedSectionIdeal hd hcmp _)
          (pow_le_weightedSectionIdeal_of_le K Z hd hZ _)
    _ ≤ weightedSectionIdeal K d ((j : ℤ) + ((e - j : ℕ) : ℤ)) :=
        (weightedSectionIdeal_mul_le_and_antitone K d).1 _ _
    _ = weightedSectionIdeal K d (e : ℤ) := by
        congr 1; omega

/-- The hard inclusion `J_e(K₁, d) ≤ ∑ⱼ J_j(N₀, d) 𝒪_X · Z^{e-j}` for `K₁ = (z_i^d) + N₀ 𝒪_X`
over a polynomial ring in the variables `z_i`. -/
private lemma weightedSectionIdeal_le_sum {X Y : Scheme.{u}} [IsAffine X] [IsAffine Y]
    {σ : Type*} (π : X ⟶ Y) (N₀ : Y.IdealSheafData) {d : ℕ} (hd : 0 < d) (e : ℕ)
    (z : σ → Γ(X, ⊤)) (f : Γ(Y, ⊤) →+* Γ(X, ⊤))
    (hz : Function.Bijective (MvPolynomial.eval₂Hom f z)) (K Z : X.IdealSheafData)
    (hN : ∀ K : Y.IdealSheafData, (K.comap π).ideal ⟨⊤, isAffineOpen_top X⟩ =
      (K.ideal ⟨⊤, isAffineOpen_top Y⟩).map f)
    (hZ : Z.ideal ⟨⊤, isAffineOpen_top X⟩ = Ideal.span (Set.range z))
    (hK : K.ideal ⟨⊤, isAffineOpen_top X⟩ =
      Ideal.span (Set.range fun i => z i ^ d) ⊔ (N₀.ideal ⟨⊤, isAffineOpen_top Y⟩).map f)
    (hJmap : ∀ e' : ℤ, (weightedSectionIdeal (N₀.comap π) d e').ideal ⟨⊤, isAffineOpen_top X⟩ =
      ((weightedSectionIdeal N₀ d e').ideal ⟨⊤, isAffineOpen_top Y⟩).map f)
    (hJ : ∀ F : LaurentPolynomial Γ(X, ⊤),
      IsIntegral (Algebra.adjoin Γ(X, ⊤)
        (reesGens ((N₀.ideal ⟨⊤, isAffineOpen_top Y⟩).map f) d)) F →
      ∀ e' : ℤ, F.coeff (-e') ∈
        (weightedSectionIdeal (N₀.comap π) d e').ideal ⟨⊤, isAffineOpen_top X⟩) :
    weightedSectionIdeal K d e ≤
      ∑ j ∈ Finset.range (e + 1), (weightedSectionIdeal N₀ d j).comap π * Z ^ (e - j) := by
  set U₀ : Y.affineOpens := ⟨⊤, isAffineOpen_top Y⟩
  set U₁ : X.affineOpens := ⟨⊤, isAffineOpen_top X⟩
  have term : ∀ j ∈ Finset.range (e + 1), ∀ c ∈ (weightedSectionIdeal N₀ d (j : ℤ)).ideal U₀,
      ∀ w ∈ (Ideal.span (Set.range z)) ^ (e - j),
      f c * w ∈ (∑ j ∈ Finset.range (e + 1),
        (weightedSectionIdeal N₀ d j).comap π * Z ^ (e - j)).ideal U₁ := by
    intro j hj c hc w hw
    have hS := Finset.single_le_sum (f := fun j : ℕ =>
      (weightedSectionIdeal N₀ d (j : ℤ)).comap π * Z ^ (e - j)) (fun _ _ => bot_le) hj
    refine (Scheme.IdealSheafData.le_def.1 hS U₁) ?_
    rw [Scheme.IdealSheafData.ideal_mul, Pi.mul_apply]
    refine Ideal.mul_mem_mul ?_ ?_
    · rw [hN]
      exact Ideal.mem_map_of_mem f hc
    · rw [Scheme.IdealSheafData.ideal_pow, Pi.pow_apply, hZ]
      exact hw
  refine le_of_ideal_top_le ?_
  intro g hg
  have hint := (mem_ideal_iff_isIntegral K hd U₁ (e : ℤ) g).1 hg
  rw [hK] at hint
  have key := coeff_mem_of_isIntegral f z hz d (N₀.ideal U₀)
    (fun e' => (weightedSectionIdeal N₀ d e').ideal U₀)
    (fun e' => (weightedSectionIdeal (N₀.comap π) d e').ideal U₁) hJ hJmap (e : ℤ) g hint
  rw [eq_sum_f_coeff_mul_prod f z hz g]
  refine Ideal.sum_mem _ fun α _ => ?_
  have hc : ((bijEquiv f z hz).symm g).coeff α ∈
      (weightedSectionIdeal N₀ d ((e : ℤ) - ((Finsupp.degree α : ℕ) : ℤ))).ideal U₀ := key α
  by_cases hm : e ≤ Finsupp.degree α
  · refine term 0 (Finset.mem_range.2 (Nat.succ_pos e)) _ (mem_ideal_weight_zero N₀ hd U₀ _) _ ?_
    exact Ideal.pow_le_pow_right (by omega) (prod_mem_pow_span z α)
  · have hj : e - Finsupp.degree α ∈ Finset.range (e + 1) :=
      Finset.mem_range.2 (by omega)
    refine term _ hj _ ?_ _ ?_
    · have : (((e - Finsupp.degree α : ℕ)) : ℤ) = (e : ℤ) - ((Finsupp.degree α : ℕ) : ℤ) := by
        omega
      rw [this]
      exact hc
    · rw [show e - (e - Finsupp.degree α) = Finsupp.degree α by omega]
      exact prod_mem_pow_span z α

end SheafAux

private lemma bijective_eval₂_appTop {R₀ : Type u} [CommRing R₀] {σ : Type} :
    Function.Bijective (MvPolynomial.eval₂Hom
      (Scheme.Hom.appTop (Spec.map (CommRingCat.ofHom
        (algebraMap R₀ (MvPolynomial σ R₀))))).hom
      (fun i => (Scheme.ΓSpecIso (.of (MvPolynomial σ R₀))).inv (MvPolynomial.X i))) := by
  set h : CommRingCat.of R₀ ⟶ CommRingCat.of (MvPolynomial σ R₀) :=
    CommRingCat.ofHom (algebraMap R₀ (MvPolynomial σ R₀)) with hh
  let e₀ : Γ(Spec (.of R₀), ⊤) ≃+* R₀ := (Scheme.ΓSpecIso (.of R₀)).commRingCatIsoToRingEquiv
  let e₁ : Γ(Spec (.of (MvPolynomial σ R₀)), ⊤) ≃+* MvPolynomial σ R₀ :=
    (Scheme.ΓSpecIso (.of (MvPolynomial σ R₀))).commRingCatIsoToRingEquiv
  set F := MvPolynomial.eval₂Hom (Scheme.Hom.appTop (Spec.map h)).hom
      (fun i => (Scheme.ΓSpecIso (.of (MvPolynomial σ R₀))).inv (MvPolynomial.X i)) with hF
  have hcomp : (e₁ : _ →+* _).comp F = (MvPolynomial.map (e₀ : _ →+* R₀)) := by
    refine MvPolynomial.ringHom_ext (fun b => ?_) (fun i => ?_)
    · have := congrArg (fun φ => φ.hom b) (Scheme.ΓSpecIso_naturality h)
      rw [RingHom.comp_apply, MvPolynomial.map_C]
      have h2 : F (MvPolynomial.C b) = (Scheme.Hom.appTop (Spec.map h)).hom b := by
        simp [F]
      rw [h2]
      exact this
    · rw [RingHom.comp_apply, MvPolynomial.map_X]
      have h2 : F (MvPolynomial.X i) =
          (Scheme.ΓSpecIso (.of (MvPolynomial σ R₀))).inv.hom (MvPolynomial.X i) := by
        simp [F]
      rw [h2]
      exact congrArg (fun φ => φ.hom (MvPolynomial.X i))
        (Scheme.ΓSpecIso (.of (MvPolynomial σ R₀))).inv_hom_id
  have hFe : (F : _ → _) = e₁.symm ∘ MvPolynomial.map (e₀ : _ →+* R₀) := by
    funext x
    have := congrArg (fun φ => φ x) hcomp
    simp only [RingHom.comp_apply, RingEquiv.toRingHom_eq_coe] at this
    simp [← this]
  rw [hFe]
  exact e₁.symm.bijective.comp (MvPolynomial.map_surjective _ e₀.surjective |> fun hs =>
    ⟨MvPolynomial.map_injective _ e₀.injective, hs⟩)

/-- **Sections of a centre in polynomial variables.** Let `R₁ = R₀[z_i : i ∈ σ]` with `σ` finite,
`π : Spec R₁ ⟶ Spec R₀` the structure morphism, `N₀` an ideal sheaf on `Spec R₀`, `d ≥ 1`,
`Z = (z_i)` and `K₁ = (z_i^d) + N₀ R₁`. Then for every `e ≥ 0`,
`J_e(K₁, d) = ∑_{j=0}^{e} J_j(N₀, d) R₁ · Z^{e-j}`. -/
@[mmp "lem_tzn1_cb_sections_polynomial"]
public theorem weightedSectionIdeal_mvPolynomial {R₀ : Type u} [CommRing R₀] {σ : Type}
    [Finite σ] (N₀ : (Spec (.of R₀)).IdealSheafData) {d : ℕ} (hd : 0 < d) (e : ℕ) :
    let π : Spec (.of (MvPolynomial σ R₀)) ⟶ Spec (.of R₀) :=
      Spec.map (CommRingCat.ofHom (algebraMap R₀ (MvPolynomial σ R₀)))
    let z : σ → Γ(Spec (.of (MvPolynomial σ R₀)), ⊤) :=
      fun i ↦ (Scheme.ΓSpecIso (.of (MvPolynomial σ R₀))).inv (X i)
    let Z := Scheme.IdealSheafData.ofIdealTop (Ideal.span (Set.range z))
    let K₁ := Scheme.IdealSheafData.ofIdealTop (Ideal.span (Set.range (z · ^ d))) + N₀.comap π
    weightedSectionIdeal K₁ d e =
      ∑ j ∈ Finset.range (e + 1), (weightedSectionIdeal N₀ d j).comap π * Z ^ (e - j) := by
  intro π z Z K₁
  haveI : Smooth π := by
    refine (HasRingHomProperty.Spec_iff (P := @Smooth)).2 ?_
    exact RingHom.smooth_algebraMap.2 inferInstance
  have hπle : (⊤ : (Spec (.of (MvPolynomial σ R₀))).Opens) ≤ π ⁻¹ᵁ ⊤ := le_top
  let U₀ : (Spec (.of R₀)).affineOpens := ⟨⊤, isAffineOpen_top _⟩
  let U₁ : (Spec (.of (MvPolynomial σ R₀))).affineOpens := ⟨⊤, isAffineOpen_top _⟩
  let f : Γ(Spec (.of R₀), ⊤) →+* Γ(Spec (.of (MvPolynomial σ R₀)), ⊤) :=
    (π.appLE ⊤ ⊤ hπle).hom
  have hfe : f = (Scheme.Hom.appTop π).hom :=
    congrArg CommRingCat.Hom.hom (Scheme.Hom.appLE_eq_app π (U := ⊤))
  have hz : Function.Bijective (MvPolynomial.eval₂Hom f z) := by
    rw [hfe]
    exact bijective_eval₂_appTop
  have hN : ∀ K : (Spec (.of R₀)).IdealSheafData,
      (K.comap π).ideal U₁ = (K.ideal U₀).map f := fun K =>
    Stacks.IdealSheaf.ideal_comap_appLE K π U₀ U₁ hπle
  have hZ : Z.ideal U₁ = Ideal.span (Set.range z) := ideal_ofIdealTop_top _
  have hK1 : K₁.ideal U₁ = Ideal.span (Set.range fun i => z i ^ d) ⊔ (N₀.ideal U₀).map f := by
    show (Scheme.IdealSheafData.ofIdealTop (Ideal.span (Set.range (z · ^ d))) ⊔
      N₀.comap π).ideal U₁ = _
    rw [Scheme.IdealSheafData.ideal_sup]
    show (Scheme.IdealSheafData.ofIdealTop (Ideal.span (Set.range (z · ^ d)))).ideal U₁ ⊔
      (N₀.comap π).ideal U₁ = _
    rw [ideal_ofIdealTop_top, hN]
  have hJmap : ∀ e' : ℤ, (weightedSectionIdeal (N₀.comap π) d e').ideal U₁ =
      ((weightedSectionIdeal N₀ d e').ideal U₀).map f := fun e' => by
    rw [weightedSectionIdeal_comap_of_smooth π N₀ hd e']
    exact hN _
  have hJ : ∀ F : LaurentPolynomial Γ(Spec (.of (MvPolynomial σ R₀)), ⊤),
      IsIntegral (Algebra.adjoin Γ(Spec (.of (MvPolynomial σ R₀)), ⊤)
        (reesGens ((N₀.ideal U₀).map f) d)) F →
      ∀ e' : ℤ, F.coeff (-e') ∈ (weightedSectionIdeal (N₀.comap π) d e').ideal U₁ := by
    intro F hF e'
    have h := integralClosure_adjoin_eq_weightedReesAlgebra (N₀.comap π) hd U₁
    rw [hN] at h
    exact (Set.ext_iff.1 h F).1 hF e'
  have hzK : ∀ i, z i ^ d ∈ K₁.ideal U₁ := fun i => by
    rw [hK1]
    exact Ideal.mem_sup_left (Ideal.subset_span ⟨i, rfl⟩)
  have hcmp : N₀.comap π ≤ weightedSectionIdeal K₁ d (d : ℤ) := by
    refine le_trans (le_of_ideal_top_le ?_ : N₀.comap π ≤ K₁)
      (le_weightedSectionIdeal_self K₁ hd)
    intro g hg
    have hgK : g ∈ K₁.ideal U₁ := by
      rw [hK1]
      exact Ideal.mem_sup_right ((hN N₀) ▸ hg)
    exact hgK
  exact le_antisymm (weightedSectionIdeal_le_sum π N₀ hd e z f hz K₁ Z hN hZ hK1 hJmap hJ)
    (sum_comap_mul_pow_le_weightedSectionIdeal π N₀ K₁ Z hd e hcmp
      (ofIdealTop_span_le_weightedSectionIdeal K₁ hd z hzK))

end MMP

end
