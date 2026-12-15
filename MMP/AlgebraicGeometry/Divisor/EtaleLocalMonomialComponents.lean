module
public import MMP.AlgebraicGeometry.Divisor.SmoothRDivisors
public import MMP.AlgebraicGeometry.Morphisms.Etale.RegularParameters
public import MMP.AlgebraicGeometry.Morphisms.ClosedPointsFiniteTypeField
public import MMP.AlgebraicGeometry.Morphisms.Smooth.PullbackGenericPointDimension
public import MMP.AlgebraicGeometry.Morphisms.Smooth.PullbackCartierOrder

/-!
# Local components of a divisor with monomial étale-local data

Let `Y` be a normal locally Noetherian scheme, `G_1, …, G_s` effective Cartier divisors on `Y` and
`E = Supp(G_1 + ⋯ + G_s)`. Let `y ∈ Y` be a closed point, `g : Y' ⟶ Y` an étale morphism with
`g(y') = y`, and `e : Y' ⟶ 𝔸^n_k` an étale morphism to affine space over an algebraically closed
field `k`, with coordinates `u_1, …, u_n`. For an injection `ι : {1, …, r} → {1, …, n}` let
`w_l = e^* u_{ι(l)}`, and suppose that every `w_l` vanishes at `y'`. Let `c ∈ ℕ^{s × r}` have
pairwise distinct nonzero columns with `g^*G_α = ∑_l c_{α l} div(w_l)` for every `α`. Then, near
`y'`, the preimage of `E` is cut out by `w_1 ⋯ w_r`: there are an open neighbourhood `Y'_0` of `y'`
and a bijection `l ↦ E_l` from `{1, …, r}` onto the components of `E` through `y` with
`g⁻¹(E_l) ∩ Y'_0 = V(w_l) ∩ Y'_0` and `g⁻¹(E) ∩ Y'_0 = V(w_1 ⋯ w_r) ∩ Y'_0`.

The functions `w_1, …, w_r` are part of a regular system of parameters at `y'`, so each `V(w_l)`
has a unique component `Z_l` through `y'`, along which `w_l` has order `1` and `w_{l'}` has order
`0` for `l' ≠ l`; hence `ord_{Z_l}(g^*G_α) = c_{α l}`. A component of `E` through `y` pulls back
near `y'` to some `Z_l`, and since pull-back along the étale morphism `g` preserves the orders of
the `G_α`, the distinct columns of `c` single out `l`.

## Main results

* `Mori.exists_bijective_preimage_support_inter_eq_zeroLocus_inter`: the components of `E` through
  `y` are in bijection with the functions `w_l`, and near `y'` their preimages are the zero loci
  `V(w_l)`.

## Implementation notes

* The hypotheses on `Y` are normality and local Noetherianity, together with the étale chart `e`
  over an algebraically closed field `k`. They are instances, as are normality and local
  Noetherianity of `Y'`, which follow from `e` being étale and are needed to speak of divisors on
  `Y'`. `Y` carries no structure morphism to `Spec k`; the point `y'` is closed because `y` is
  closed and `g` is étale.
* The `r` chosen coordinates of `𝔸^n` are given by an injection `ι : Fin r → n`, and
  `w l = e^*(u_{ι l})`. That `w_l` vanishes at `y'` is `y' ∈ V(w_l)`.
* Divisors are Weil divisors `Mori.Divisor`; the pull-back `g^*G_α` is a divisor `G' α` with
  `(G α).IsPullback g _ (G' α)`. The rational function `w_l ∈ K(Y')` is a unit `ψ l`, whose
  component at every irreducible component of `Y'` is the germ of `w l`. The relation
  `g^*G_α = ∑_l c_{α l} div(w_l)` is expressed as: `∏_l (ψ l) ^ c_{α l}` is a local equation of
  `G' α` on all of `Y'`.
* The components of `E` are the prime divisors in the support of `∑_α G_α` (`E` is a finite
  union of prime divisors, none containing another), and those through `y` are recorded as a
  subtype. That the `E_l` are pairwise distinct and exhaust the components through `y` is
  bijectivity of `l ↦ E_l`. The equalities of preimages are equalities of underlying sets.

## References

* [D. Abramovich, K. Karu, *Weak semistable reduction in characteristic 0*][AK00]
-/

open CategoryTheory AlgebraicGeometry

universe u

namespace MMP.Mori

namespace LocalComponentsAux

section PolynomialRing

open MvPolynomial

private theorem height_eq_card_of_isMaximal (k : Type u) [Field k] (α : Type u) [Fintype α]
    (q : Ideal (MvPolynomial α k)) [q.IsMaximal] :
      q.height = Fintype.card α := by
  revert q
  refine Fintype.induction_empty_option (P := fun α _ => ∀ (q : Ideal (MvPolynomial α k))
    [q.IsMaximal], q.height = Fintype.card α) ?_ ?_ ?_ α
  · intro α β _ e ih q hq
    letI : Fintype α := Fintype.ofEquiv β e.symm
    let f : MvPolynomial α k ≃+* MvPolynomial β k := (MvPolynomial.renameEquiv k e).toRingEquiv
    haveI : (q.comap f).IsMaximal := Ideal.comap_isMaximal_of_surjective f.toRingHom f.surjective
    have h1 := ih (q.comap f)
    rw [RingEquiv.height_comap] at h1
    rw [h1]
    exact_mod_cast Fintype.card_congr e
  · intro q hq
    have hfield : IsField (MvPolynomial PEmpty k) :=
      MulEquiv.isField (Field.toIsField k) (MvPolynomial.isEmptyRingEquiv k PEmpty).toMulEquiv
    have : q = ⊥ := by
      letI := hfield.toField
      exact (Ideal.eq_bot_or_top q).resolve_right hq.ne_top
    simp [this]
  · intro α _ ih q hq
    let f : MvPolynomial (Option α) k ≃+* Polynomial (MvPolynomial α k) :=
      (MvPolynomial.optionEquivLeft k α).toRingEquiv
    haveI : (q.comap f.symm.toRingHom).IsMaximal :=
      Ideal.comap_isMaximal_of_surjective f.symm.toRingHom f.symm.surjective
    set P : Ideal (Polynomial (MvPolynomial α k)) := q.comap f.symm.toRingHom with hP
    have hPh : P.height = q.height := by
      have := RingEquiv.height_comap f.symm q
      exact this
    have hmax : (P.comap Polynomial.C).IsMaximal :=
      Polynomial.isMaximal_comap_C_of_isJacobsonRing P
    have hlies : P.LiesOver (P.comap Polynomial.C) := ⟨rfl⟩
    have h1 := Polynomial.height_eq_height_add_one (P.comap Polynomial.C) P
    rw [ih _] at h1
    rw [← hPh, h1]
    simp [Fintype.card_option]

private theorem taylor_mem_span {k : Type u} [Field k] {n : Type u} (a : n → k)
    (f : MvPolynomial n k) :
    f - C (aeval a f) ∈ Ideal.span (Set.range fun i => (X i - C (a i) : MvPolynomial n k)) := by
  induction f using MvPolynomial.induction_on with
  | C c => simp
  | add p q hp hq =>
    have := Ideal.add_mem _ hp hq
    convert this using 1
    simp only [map_add]; ring
  | mul_X p i hp =>
    have h1 := Ideal.add_mem (Ideal.span (Set.range fun i => (X i - C (a i) : MvPolynomial n k)))
      (Ideal.mul_mem_right (X i) _ hp)
        (Ideal.mul_mem_left _ (C (aeval a p)) (Ideal.subset_span ⟨i, rfl⟩))
    convert h1 using 1
    simp only [map_mul, aeval_X, aeval_C, algebraMap_eq]
    ring

private theorem vanishingIdeal_eq_span {k : Type u} [Field k] {n : Type u} (a : n → k) :
    (MvPolynomial.vanishingIdeal k {a} : Ideal (MvPolynomial n k)) =
      Ideal.span (Set.range fun i => (X i - C (a i) : MvPolynomial n k)) := by
  apply le_antisymm
  · intro f hf
    rw [mem_vanishingIdeal_singleton_iff] at hf
    have := taylor_mem_span a f
    rwa [hf, map_zero, sub_zero] at this
  · rw [Ideal.span_le]
    rintro _ ⟨i, rfl⟩
    simp [SetLike.mem_coe, mem_vanishingIdeal_singleton_iff]

private theorem exists_span_eq_maximalIdeal_of_isLocalization {k : Type u} [Field k]
    [IsAlgClosed k] {n : Type u} [Finite n] {Γ A : Type*} [CommRing Γ] [CommRing A]
    [IsLocalRing A] [Algebra Γ A] (θ : MvPolynomial n k ≃+* Γ) (q : Ideal Γ) [q.IsMaximal]
    [IsLocalization.AtPrime A q] :
    ∃ a : n → k, Ideal.span (Set.range fun i => algebraMap Γ A (θ (X i - C (a i)))) =
        IsLocalRing.maximalIdeal A ∧ ringKrullDim A = Nat.card n := by
  have hqP : (q.comap θ.toRingHom).IsMaximal :=
    Ideal.comap_isMaximal_of_surjective θ.toRingHom θ.surjective
  obtain ⟨a, ha⟩ := (MvPolynomial.isMaximal_iff_eq_vanishingIdeal_singleton
    (I := q.comap θ.toRingHom)).1 hqP
  rw [vanishingIdeal_eq_span] at ha
  refine ⟨a, ?_, ?_⟩
  · rw [← IsLocalization.AtPrime.map_eq_maximalIdeal q A]
    have hq : q = (Ideal.span (Set.range fun i => (X i - C (a i) : MvPolynomial n k))).map
        θ.toRingHom := by
      rw [← ha]
      exact (Ideal.map_comap_of_surjective θ.toRingHom (θ.surjective : Function.Surjective
        θ.toRingHom) q).symm
    rw [hq, Ideal.map_map, Ideal.map_span]
    congr 1
    ext x
    simp [Set.mem_image, Set.mem_range]
  · rw [IsLocalization.AtPrime.ringKrullDim_eq_height q A]
    have hh : q.height = (q.comap θ.toRingHom).height := (RingEquiv.height_comap θ q).symm
    letI : Fintype n := Fintype.ofFinite n
    rw [hh, height_eq_card_of_isMaximal k n, Nat.card_eq_fintype_card]
    rfl

end PolynomialRing

section RegularParameters

open IsLocalRing

/-- Elements of a regular system of parameters generate prime ideals of height one, and are
independent. -/
private theorem rsop_span_singleton {R : Type*} [CommRing R] [IsLocalRing R]
    [IsNoetherianRing R] {N : ℕ} {z : Fin N → R} (hz : IsRegularSystemOfParameters z)
    (i : Fin N) :
    (Ideal.span {z i}).IsPrime ∧ (Ideal.span {z i}).height = 1 ∧
      ∀ j, i ≠ j → z j ∉ Ideal.span {z i} := by
  haveI hreg : IsRegularLocalRing R := isRegularLocalRing_of_isRegularSystemOfParameters hz
  have h0 := hz.isRegularLocalRing_quotient_span_image (∅ : Finset (Fin N))
  haveI : IsDomain R := by
    have hd : IsDomain (R ⧸ (⊥ : Ideal R)) := by
      have := h0.2.2
      rwa [Finset.coe_empty, Set.image_empty, Ideal.span_empty] at this
    exact Function.Injective.isDomain (RingEquiv.quotientBot R).symm
      (RingEquiv.quotientBot R).symm.injective
  have hN : ringKrullDim R = N := hz.2
  have h1 := hz.isRegularLocalRing_quotient_span_image ({i} : Finset (Fin N))
  have hspan : Ideal.span (z '' (({i} : Finset (Fin N)) : Set (Fin N))) = Ideal.span {z i} := by
    simp
  rw [hspan] at h1
  have hprime : (Ideal.span {z i}).IsPrime :=
    (Ideal.Quotient.isDomain_iff_prime _).mp h1.2.2
  have hzi : z i ≠ 0 := by
    intro h0
    have h3 := h1.2.1
    rw [h0] at h3
    simp only [Finset.card_singleton] at h3
    have hq : ringKrullDim (R ⧸ (Ideal.span {(0 : R)})) = ringKrullDim R := by
      rw [Ideal.span_singleton_eq_bot.mpr rfl]
      exact (RingEquiv.ringKrullDim (RingEquiv.quotientBot R))
    rw [hq, hN] at h3
    have : (N : WithBot ℕ∞) = ((N - 1 : ℕ) : WithBot ℕ∞) := h3
    have h4 : N = N - 1 := by exact_mod_cast this
    have hNpos : 0 < N := i.pos
    omega
  refine ⟨hprime, ?_, ?_⟩
  · have hmin : Ideal.span {z i} ∈ (Ideal.span {z i}).minimalPrimes :=
      by rw [Ideal.minimalPrimes_eq_subsingleton_self]; exact rfl
    have hle := Ideal.height_le_one_of_isPrincipal_of_mem_minimalPrimes _ _ hmin
    have hge : 1 ≤ (Ideal.span {z i}).height :=
      Ideal.one_le_height_span_singleton_of_mem_nonZeroDivisors
        (mem_nonZeroDivisors_of_ne_zero hzi)
    exact le_antisymm hle hge
  · intro j hij hmem
    have h2 := hz.isRegularLocalRing_quotient_span_image ({i, j} : Finset (Fin N))
    have hcard2 : ({i, j} : Finset (Fin N)).card = 2 := by
      rw [Finset.card_pair hij]
    have hN2 : 2 ≤ N := by
      have : ({i, j} : Finset (Fin N)).card ≤ N := by
        simpa using Finset.card_le_univ ({i, j} : Finset (Fin N))
      omega
    have hspan2 : Ideal.span (z '' (({i, j} : Finset (Fin N)) : Set (Fin N))) =
        Ideal.span {z i} := by
      apply le_antisymm
      · rw [Ideal.span_le]
        rintro _ ⟨x, hx, rfl⟩
        simp only [Finset.coe_insert, Finset.coe_singleton, Set.mem_insert_iff,
          Set.mem_singleton_iff] at hx
        rcases hx with rfl | rfl
        · exact Ideal.subset_span rfl
        · exact hmem
      · rw [Ideal.span_le]
        rintro _ rfl
        exact Ideal.subset_span ⟨i, by simp, rfl⟩
    rw [hspan2] at h2
    have h5 := h1.2.1
    have h6 := h2.2.1
    rw [h5] at h6
    simp only [Finset.card_singleton, hcard2] at h6
    have : ((N - 1 : ℕ) : WithBot ℕ∞) = ((N - 2 : ℕ) : WithBot ℕ∞) := h6
    have h7 : N - 1 = N - 2 := by exact_mod_cast this
    omega

end RegularParameters

section AffineSpaceChart

open IsLocalRing MvPolynomial

private theorem exists_rsop_stalk_affineSpace {k : Type u} [Field k] [IsAlgClosed k]
    {n : Type u} [Finite n] (x₀ : 𝔸(n; Spec (.of k))) (hx₀ : IsClosed {x₀})
    {r : ℕ} (ι : Fin r → n) (hι : Function.Injective ι)
    (hw : ∀ l, ((𝔸(n; Spec (.of k))).presheaf.germ ⊤ x₀ trivial).hom
      (AffineSpace.coord (Spec (.of k)) (ι l)) ∈
        maximalIdeal ((𝔸(n; Spec (.of k))).presheaf.stalk x₀)) :
    ∃ (m : ℕ) (z : Fin m → (𝔸(n; Spec (.of k))).presheaf.stalk x₀),
      IsRegularSystemOfParameters (Fin.append (fun l : Fin r =>
        ((𝔸(n; Spec (.of k))).presheaf.germ ⊤ x₀ trivial).hom
          (AffineSpace.coord (Spec (.of k)) (ι l))) z) := by
  have hU : IsAffineOpen (⊤ : (𝔸(n; Spec (.of k))).Opens) := isAffineOpen_top _
  let q : Ideal Γ(𝔸(n; Spec (.of k)), ⊤) := (hU.primeIdealOf ⟨x₀, trivial⟩).asIdeal
  letI : Algebra Γ(𝔸(n; Spec (.of k)), ⊤) ((𝔸(n; Spec (.of k))).presheaf.stalk x₀) :=
    ((𝔸(n; Spec (.of k))).presheaf.germ ⊤ x₀ trivial).hom.toAlgebra
  haveI : IsLocalization.AtPrime ((𝔸(n; Spec (.of k))).presheaf.stalk x₀) q :=
    hU.isLocalization_stalk ⟨x₀, trivial⟩
  have hqmax : q.IsMaximal := by
    rw [← PrimeSpectrum.isClosed_singleton_iff_isMaximal]
    have : ({hU.primeIdealOf ⟨x₀, trivial⟩} : Set (PrimeSpectrum Γ(𝔸(n; Spec (.of k)), ⊤))) =
        hU.fromSpec ⁻¹' {x₀} := by
      ext p
      simp only [Set.mem_singleton_iff, Set.mem_preimage]
      constructor
      · rintro rfl
        exact hU.fromSpec_primeIdealOf ⟨x₀, trivial⟩
      · intro h
        exact hU.fromSpec.isOpenEmbedding.injective
          (h.trans (hU.fromSpec_primeIdealOf ⟨x₀, trivial⟩).symm)
    rw [this]
    exact hx₀.preimage hU.fromSpec.continuous
  let ψ : Γ(𝔸(n; Spec (.of k)), ⊤) ⟶ CommRingCat.of (MvPolynomial n k) :=
    (AffineSpace.SpecIso n (CommRingCat.of k)).inv.appTop ≫
      (Scheme.ΓSpecIso (CommRingCat.of (MvPolynomial n k))).hom
  haveI : IsIso (AffineSpace.SpecIso n (CommRingCat.of k)).inv.appTop :=
    inferInstanceAs (IsIso (Scheme.Γ.map (AffineSpace.SpecIso n (CommRingCat.of k)).inv.op))
  haveI : IsIso ψ := inferInstance
  let e₀ : Γ(𝔸(n; Spec (.of k)), ⊤) ≃+* MvPolynomial n k :=
    (asIso ψ).commRingCatIsoToRingEquiv
  let θ : MvPolynomial n k ≃+* Γ(𝔸(n; Spec (.of k)), ⊤) := e₀.symm
  have hθ : ∀ i, θ (X i) = AffineSpace.coord (Spec (.of k)) i := by
    intro i
    rw [RingEquiv.symm_apply_eq]
    change X i = ψ.hom _
    simp only [ψ, CommRingCat.hom_comp, RingHom.comp_apply]
    erw [AffineSpace.SpecIso_inv_appTop_coord]
    exact ((Scheme.ΓSpecIso (CommRingCat.of (MvPolynomial n k))).inv_hom_id_apply (X i)).symm
  obtain ⟨a, hspan, hdim⟩ := exists_span_eq_maximalIdeal_of_isLocalization
    (A := (𝔸(n; Spec (.of k))).presheaf.stalk x₀) θ q
  have ht_germ : ∀ i, algebraMap Γ(𝔸(n; Spec (.of k)), ⊤)
      ((𝔸(n; Spec (.of k))).presheaf.stalk x₀) (θ (X i - C (a i))) =
      ((𝔸(n; Spec (.of k))).presheaf.germ ⊤ x₀ trivial).hom
        (AffineSpace.coord (Spec (.of k)) i) -
      algebraMap Γ(𝔸(n; Spec (.of k)), ⊤) ((𝔸(n; Spec (.of k))).presheaf.stalk x₀)
        (θ (C (a i))) := by
    intro i
    rw [map_sub, map_sub, hθ]
    rfl
  have ha0 : ∀ l, a (ι l) = 0 := by
    intro l
    by_contra hne
    have h1 := hw l
    have h2 : algebraMap Γ(𝔸(n; Spec (.of k)), ⊤)
        ((𝔸(n; Spec (.of k))).presheaf.stalk x₀) (θ (X (ι l) - C (a (ι l)))) ∈
        maximalIdeal ((𝔸(n; Spec (.of k))).presheaf.stalk x₀) := by
      rw [← hspan]; exact Ideal.subset_span ⟨ι l, rfl⟩
    rw [ht_germ] at h2
    have h3 := Ideal.sub_mem _ h1 h2
    rw [sub_sub_cancel] at h3
    have hu : IsUnit (algebraMap Γ(𝔸(n; Spec (.of k)), ⊤)
        ((𝔸(n; Spec (.of k))).presheaf.stalk x₀) (θ (C (a (ι l))))) :=
      (((isUnit_iff_ne_zero.mpr hne).map (MvPolynomial.C : k →+* MvPolynomial n k)).map θ).map
        (algebraMap _ _)
    exact (mem_maximalIdeal _).mp h3 hu
  classical
  letI : Fintype n := Fintype.ofFinite n
  let J := {i : n // i ∉ Set.range ι}
  let eJ : Fin (Fintype.card J) ≃ J := (Fintype.equivFin J).symm
  have hcard : Nat.card n = r + Fintype.card J := by
    have e1 : (↥(Set.range ι) ⊕ ↥(Set.range ι)ᶜ) ≃ n := Equiv.Set.sumCompl (Set.range ι)
    rw [← Nat.card_congr e1, Nat.card_sum]
    congr 1
    · rw [Nat.card_congr (Equiv.ofInjective ι hι).symm]; simp
    · rw [Nat.card_eq_fintype_card]
      rfl
  have hx : ∀ l : Fin r, ((𝔸(n; Spec (.of k))).presheaf.germ ⊤ x₀ trivial).hom
      (AffineSpace.coord (Spec (.of k)) (ι l)) = algebraMap Γ(𝔸(n; Spec (.of k)), ⊤)
      ((𝔸(n; Spec (.of k))).presheaf.stalk x₀) (θ (X (ι l) - C (a (ι l)))) := by
    intro l
    rw [ht_germ, ha0 l]
    simp
  refine ⟨Fintype.card J, fun j => algebraMap Γ(𝔸(n; Spec (.of k)), ⊤)
    ((𝔸(n; Spec (.of k))).presheaf.stalk x₀) (θ (X (eJ j).1 - C (a (eJ j).1))), ?_, ?_⟩
  · rw [← hspan]
    congr 1
    ext y
    constructor
    · rintro ⟨p, rfl⟩
      refine Fin.addCases (fun l => ?_) (fun j => ?_) p
      · simp only [Fin.append_left]
        rw [hx l]
        exact ⟨ι l, rfl⟩
      · simp only [Fin.append_right]
        exact ⟨(eJ j).1, rfl⟩
    · rintro ⟨i, rfl⟩
      by_cases hi : i ∈ Set.range ι
      · obtain ⟨l, rfl⟩ := hi
        refine ⟨Fin.castAdd _ l, ?_⟩
        simp only [Fin.append_left]
        exact hx l
      · refine ⟨Fin.natAdd r (eJ.symm ⟨i, hi⟩), ?_⟩
        simp only [Fin.append_right, Equiv.apply_symm_apply]
  · rw [hdim, hcard]

private theorem germ_appTop_eq {X Y : Scheme.{u}} (f : X ⟶ Y) (x : X) (s : Γ(Y, ⊤)) :
    (X.presheaf.germ ⊤ x trivial).hom (f.appTop s) =
      (f.stalkMap x).hom ((Y.presheaf.germ ⊤ (f x) trivial).hom s) :=
  (congrArg (fun φ => φ.hom s) (Scheme.Hom.germ_stalkMap f ⊤ x trivial)).symm

private theorem exists_rsop_of_etale_chart {k : Type u} [Field k] [IsAlgClosed k]
    {Y' : Scheme.{u}} {n : Type u} [Finite n] (e : Y' ⟶ 𝔸(n; Spec (.of k))) [Etale e] (y' : Y')
    (hy' : IsClosed {y'}) {r : ℕ} (ι : Fin r → n) (hι : Function.Injective ι)
    (hw : ∀ l, y' ∈ Y'.zeroLocus {e.appTop (AffineSpace.coord (Spec (.of k)) (ι l))}) :
    ∃ (m : ℕ) (z : Fin (r + m) → Y'.presheaf.stalk y'), IsRegularSystemOfParameters z ∧
      ∀ l, z (Fin.castAdd m l) = (Y'.presheaf.germ ⊤ y' trivial).hom
        (e.appTop (AffineSpace.coord (Spec (.of k)) (ι l))) := by
  have hx₀ : IsClosed {e y'} := by
    have := MMP.closedPoints_of_locallyOfFiniteType_field k
    exact this.2.2 (e ≫ 𝔸(n; Spec (.of k)) ↘ Spec (.of k)) (𝔸(n; Spec (.of k)) ↘ Spec (.of k))
      e rfl y' hy'
  have hw' : ∀ l, ((𝔸(n; Spec (.of k))).presheaf.germ ⊤ (e y') trivial).hom
      (AffineSpace.coord (Spec (.of k)) (ι l)) ∈
        maximalIdeal ((𝔸(n; Spec (.of k))).presheaf.stalk (e y')) := by
    intro l
    by_contra hnm
    have hunit : IsUnit (((𝔸(n; Spec (.of k))).presheaf.germ ⊤ (e y') trivial).hom
        (AffineSpace.coord (Spec (.of k)) (ι l))) := by
      by_contra hnu
      exact hnm ((mem_maximalIdeal _).mpr hnu)
    have h1 := hw l
    rw [Scheme.zeroLocus_singleton, Set.mem_compl_iff, SetLike.mem_coe,
      Scheme.mem_basicOpen _ _ y' (by trivial)] at h1
    apply h1
    rw [germ_appTop_eq]
    exact hunit.map _
  obtain ⟨m, z, hz⟩ := exists_rsop_stalk_affineSpace (e y') hx₀ ι hι hw'
  obtain ⟨-, -, -, hrsop⟩ := MMP.Etale.exists_ringEquiv_adicCompletion_stalk_and_regular_parameters
    (𝔸(n; Spec (.of k)) ↘ Spec (.of k)) e y' hy'
  obtain ⟨m', w, hw''⟩ := (hrsop (fun l : Fin r =>
      ((𝔸(n; Spec (.of k))).presheaf.germ ⊤ (e y') trivial).hom
        (AffineSpace.coord (Spec (.of k)) (ι l)))).1.1 ⟨m, z, hz⟩
  refine ⟨m', Fin.append _ w, hw'', fun l => ?_⟩
  rw [Fin.append_left]
  simp only [Function.comp_apply]
  rw [germ_appTop_eq]

end AffineSpaceChart

section Topology

open TopologicalSpace

/-- Every irreducible subset of `C` is contained in a maximal irreducible subset of `C`. -/
private theorem exists_maximal_isIrreducible_superset {X : Type*} [TopologicalSpace X]
    {C T : Set X} (hT : IsIrreducible T) (hTC : T ⊆ C) :
    ∃ Z, Maximal (fun W => IsIrreducible W ∧ W ⊆ C) Z ∧ T ⊆ Z := by
  obtain ⟨m, hsm, hm⟩ := zorn_subset_nonempty { t : Set X | IsPreirreducible t ∧ t ⊆ C }
    (fun c hc hcc _ =>
      ⟨⋃₀ c, ⟨fun u v hu hv ⟨y, hy, hyu⟩ ⟨x, hx, hxv⟩ =>
          let ⟨p, hpc, hyp⟩ := Set.mem_sUnion.1 hy
          let ⟨q, hqc, hxq⟩ := Set.mem_sUnion.1 hx
          Or.casesOn (hcc.total hpc hqc)
            (fun hpq : p ⊆ q =>
              let ⟨x, hxp, hxuv⟩ := (hc hqc).1 u v hu hv ⟨y, hpq hyp, hyu⟩ ⟨x, hxq, hxv⟩
              ⟨x, Set.mem_sUnion_of_mem hxp hqc, hxuv⟩)
            fun hqp : q ⊆ p =>
            let ⟨x, hxp, hxuv⟩ := (hc hpc).1 u v hu hv ⟨y, hyp, hyu⟩ ⟨x, hqp hxq, hxv⟩
            ⟨x, Set.mem_sUnion_of_mem hxp hpc, hxuv⟩,
          Set.sUnion_subset fun t ht => (hc ht).2⟩,
        fun _ hxc => Set.subset_sUnion_of_mem hxc⟩)
    T ⟨hT.isPreirreducible, hTC⟩
  have hmirr : IsIrreducible m := ⟨hT.nonempty.mono hsm, hm.prop.1⟩
  refine ⟨m, ⟨⟨hmirr, hm.prop.2⟩, fun W hW hmW => ?_⟩, hsm⟩
  exact (hm.eq_of_subset ⟨hW.1.isPreirreducible, hW.2⟩ hmW).symm.subset

/-- A maximal irreducible subset of a closed set is closed. -/
private theorem isClosed_of_maximal {X : Type*} [TopologicalSpace X] {C Z : Set X}
    (hC : IsClosed C) (hZ : Maximal (fun W => IsIrreducible W ∧ W ⊆ C) Z) : IsClosed Z := by
  have h1 : IsIrreducible (closure Z) := hZ.1.1.closure
  have h2 : closure Z ⊆ C := closure_minimal hZ.1.2 hC
  have := hZ.2 ⟨h1, h2⟩ subset_closure
  exact closure_subset_iff_isClosed.mp this

/-- If every irreducible closed subset of a closed set `C` containing `y` lies in `Z ⊆ C`, then `C`
and `Z` agree on an open neighbourhood of `y`. -/
private theorem exists_isOpen_inter_eq {X : Scheme.{u}} [IsLocallyNoetherian X] {C Z : Set X}
    (hC : IsClosed C) (hZC : Z ⊆ C) (y : X)
    (h : ∀ T : Set X, IsIrreducible T → IsClosed T → T ⊆ C → y ∈ T → T ⊆ Z) :
    ∃ U : X.Opens, y ∈ U ∧ C ∩ (U : Set X) = Z ∩ (U : Set X) := by
  obtain ⟨N, hN, hyN, -⟩ := Opens.isBasis_iff_nbhd.mp X.isBasis_affineOpens
    (show y ∈ (⊤ : X.Opens) from trivial)
  haveI : IsNoetherianRing Γ(X, N) := IsLocallyNoetherian.component_noetherian ⟨N, hN⟩
  haveI : NoetherianSpace (Set.Elem (N : Set X)) := noetherianSpace_of_isAffineOpen N hN
  have hC' : IsClosed ((Subtype.val : Set.Elem (N : Set X) → X) ⁻¹' C) :=
    hC.preimage continuous_subtype_val
  obtain ⟨S, hSfin, hScl, hSirr, hSeq⟩ := NoetherianSpace.exists_finite_set_isClosed_irreducible hC'
  set B : Set (Set.Elem (N : Set X)) :=
    ⋃₀ {t | t ∈ S ∧ (⟨y, hyN⟩ : Set.Elem (N : Set X)) ∉ t} with hB
  have hBcl : IsClosed B := by
    refine (hSfin.subset (fun t ht => ht.1)).isClosed_sUnion fun t ht => hScl t ht.1
  have hUo : IsOpen ((Subtype.val : Set.Elem (N : Set X) → X) '' Bᶜ) :=
    N.isOpen.isOpenMap_subtype_val _ hBcl.isOpen_compl
  refine ⟨⟨_, hUo⟩, ⟨⟨y, hyN⟩, ?_, rfl⟩, ?_⟩
  · rintro ⟨t, ⟨_, hyt⟩, hyt'⟩
    exact hyt hyt'
  · ext x
    constructor
    · rintro ⟨hxC, ⟨xN, hxB, rfl⟩⟩
      refine ⟨?_, xN, hxB, rfl⟩
      have hxC' : xN ∈ (Subtype.val : N → X) ⁻¹' C := hxC
      obtain ⟨t, htS, hxt⟩ := (Set.ext_iff.mp hSeq xN).mp hxC'
      have hyt : (⟨y, hyN⟩ : N) ∈ t := by
        by_contra hyt
        exact hxB ⟨t, ⟨htS, hyt⟩, hxt⟩
      have hTirr : IsIrreducible ((Subtype.val : N → X) '' t) :=
        (hSirr t htS).image _ continuous_subtype_val.continuousOn
      have hTC : (Subtype.val : N → X) '' t ⊆ C := by
        rintro _ ⟨z, hz, rfl⟩
        exact (Set.ext_iff.mp hSeq z).mpr ⟨t, htS, hz⟩
      have := h (closure ((Subtype.val : N → X) '' t)) hTirr.closure isClosed_closure
        (closure_minimal hTC hC) (subset_closure ⟨_, hyt, rfl⟩)
      exact this (subset_closure ⟨xN, hxt, rfl⟩)
    · rintro ⟨hxZ, hxU⟩
      exact ⟨hZC hxZ, hxU⟩

end Topology

section Stalks

open CategoryTheory IsLocalRing MMP.Intersection

variable {X : Scheme.{u}}

/-- The coheight of a generization `y ⤳ x` is the height of its prime in `𝒪_{X,x}`. -/
private theorem coheight_eq_height_primeOfSpecializes {y x : X} (h : y ⤳ x) :
    Order.coheight y = (primeOfSpecializes h).height := by
  let := (X.presheaf.stalkSpecializes h).hom.toAlgebra
  have := isLocalization_stalkSpecializes h
  have e := IsLocalization.AtPrime.ringKrullDim_eq_height (primeOfSpecializes h)
    (X.presheaf.stalk y)
  rw [ringKrullDim_stalk_eq_coheight] at e
  exact_mod_cast e

/-- A prime of height one contained in a prime of height one is equal to it. -/
private theorem eq_of_le_of_height_eq_one {R : Type*} [CommRing R] {p q : Ideal R} [p.IsPrime]
    (hp : p.height = 1) (hq : q.height = 1) (hpq : p ≤ q) : p = q := by
  by_contra hne
  haveI : p.FiniteHeight := (Ideal.finiteHeight_iff p).mpr (Or.inr (by rw [hp]; simp))
  have := Ideal.height_strict_mono_of_isPrime (lt_of_le_of_ne hpq hne)
  rw [hp, hq] at this
  exact lt_irrefl _ this

/-- A generization of a generization has a smaller prime. -/
private theorem primeOfSpecializes_trans_le {z ξ x : X} (h₁ : z ⤳ ξ) (h₂ : ξ ⤳ x) :
    primeOfSpecializes (h₁.trans h₂) ≤ primeOfSpecializes h₂ := by
  intro a ha
  by_contra hna
  have hu : IsUnit ((X.presheaf.stalkSpecializes h₂).hom a) := by
    by_contra hnu
    exact hna ((mem_maximalIdeal _).mpr hnu)
  have : (X.presheaf.stalkSpecializes (h₁.trans h₂)).hom a =
      (X.presheaf.stalkSpecializes h₁).hom ((X.presheaf.stalkSpecializes h₂).hom a) := by
    rw [← ConcreteCategory.comp_apply, TopCat.Presheaf.stalkSpecializes_comp]
  have hmem : (X.presheaf.stalkSpecializes (h₁.trans h₂)).hom a ∈ maximalIdeal _ := ha
  rw [this] at hmem
  exact (mem_maximalIdeal _).mp hmem (hu.map _)

/-- A generization of `x` is determined by its prime in `𝒪_{X,x}`. -/
private theorem eq_of_primeOfSpecializes_eq {y₁ y₂ x : X} (h₁ : y₁ ⤳ x) (h₂ : y₂ ⤳ x)
    (h : primeOfSpecializes h₁ = primeOfSpecializes h₂) : y₁ = y₂ := by
  have e1 := fromSpecStalk_primeOfSpecializes h₁
  have e2 := fromSpecStalk_primeOfSpecializes h₂
  have : (⟨primeOfSpecializes h₁, inferInstance⟩ : PrimeSpectrum (X.presheaf.stalk x)) =
      ⟨primeOfSpecializes h₂, inferInstance⟩ := PrimeSpectrum.ext h
  rw [← e1, ← e2, this]

/-- The generization map between the stalks at equal points preserves the maximal ideal. -/
private theorem stalkSpecializes_mem_maximalIdeal_of_eq {u v : X} (huv : u = v)
    (h : u ⤳ v) {a : X.presheaf.stalk v} (ha : a ∈ maximalIdeal (X.presheaf.stalk v)) :
    (X.presheaf.stalkSpecializes h).hom a ∈ maximalIdeal (X.presheaf.stalk u) := by
  subst huv
  have : X.presheaf.stalkSpecializes h = 𝟙 _ := TopCat.Presheaf.stalkSpecializes_refl _ _
  rw [this]
  exact ha

/-- A point over a closed point under an étale morphism is closed. -/
private theorem isClosed_singleton_of_etale {Y Y' : Scheme.{u}} (g : Y' ⟶ Y) [Etale g]
    (y' : Y') (hy : IsClosed ({g y'} : Set Y)) : IsClosed ({y'} : Set Y') := by
  rw [← closure_subset_iff_isClosed]
  intro x hx
  have h : y' ⤳ x := specializes_iff_mem_closure.mpr hx
  have hgx : g x = g y' := by
    have h1 : g y' ⤳ g x := g.base.hom.map_specializes h
    have h2 : g x ∈ closure {g y'} := specializes_iff_mem_closure.mp h1
    rw [hy.closure_eq] at h2
    exact h2
  letI : Algebra (Y.presheaf.stalk (g x)) (Y'.presheaf.stalk x) := (g.stalkMap x).hom.toAlgebra
  haveI : IsLocalHom (algebraMap (Y.presheaf.stalk (g x)) (Y'.presheaf.stalk x)) :=
    (inferInstance : IsLocalHom (g.stalkMap x).hom)
  haveI : Algebra.FormallyUnramified (Y.presheaf.stalk (g x)) (Y'.presheaf.stalk x) :=
    FormallyUnramified.stalkMap g x
  haveI : Algebra.EssFiniteType (Y.presheaf.stalk (g x)) (Y'.presheaf.stalk x) :=
    LocallyOfFiniteType.stalkMap g x
  have hm := Algebra.FormallyUnramified.map_maximalIdeal
    (R := Y.presheaf.stalk (g x)) (S := Y'.presheaf.stalk x)
  have hle : maximalIdeal (Y'.presheaf.stalk x) ≤ primeOfSpecializes h := by
    rw [← hm]
    rw [Ideal.map_le_iff_le_comap]
    intro a ha
    show (Y'.presheaf.stalkSpecializes h).hom ((g.stalkMap x).hom a) ∈
      maximalIdeal (Y'.presheaf.stalk y')
    rw [← Scheme.Hom.stalkSpecializes_stalkMap_apply g y' x h a]
    have hb := stalkSpecializes_mem_maximalIdeal_of_eq hgx.symm
      (g.base.hom.map_specializes h) ha
    exact (mem_maximalIdeal _).mpr fun hu =>
      (mem_maximalIdeal _).mp hb (isUnit_of_map_unit (g.stalkMap y').hom _ hu)
  have hq : primeOfSpecializes h = maximalIdeal (Y'.presheaf.stalk x) :=
    le_antisymm (le_maximalIdeal (Ideal.IsPrime.ne_top inferInstance)) hle
  have hq' : primeOfSpecializes (specializes_refl x) = maximalIdeal (Y'.presheaf.stalk x) := by
    change Ideal.comap _ _ = _
    rw [TopCat.Presheaf.stalkSpecializes_refl]
    ext a
    simp
  have e1 := fromSpecStalk_primeOfSpecializes h
  have e2 := fromSpecStalk_primeOfSpecializes (specializes_refl x)
  have : (⟨primeOfSpecializes h, inferInstance⟩ : PrimeSpectrum (Y'.presheaf.stalk x)) =
      ⟨primeOfSpecializes (specializes_refl x), inferInstance⟩ :=
    PrimeSpectrum.ext (hq.trans hq'.symm)
  rw [this, e2] at e1
  exact e1

end Stalks

section Divisors

open CategoryTheory IsLocalRing MMP.Intersection

section Orders

variable {X : Scheme.{u}} [IsLocallyNoetherian X] [IsNormal X]

private theorem toComponent_stalkSpecializes_germ (E : PrimeDivisor X) {x : X}
    (h : E.genericPoint ⤳ x) (t : Γ(X, ⊤)) :
    E.toComponent.hom ((X.presheaf.stalkSpecializes h).hom ((X.presheaf.germ ⊤ x trivial).hom t)) =
      (X.presheaf.germ ⊤ (componentGenericPoint X E.component) trivial).hom t := by
  have e1 : (X.presheaf.stalkSpecializes h).hom ((X.presheaf.germ ⊤ x trivial).hom t) =
      (X.presheaf.germ ⊤ E.genericPoint trivial).hom t :=
    TopCat.Presheaf.germ_stalkSpecializes_apply X.presheaf (U := ⊤) (y := x) trivial h t
  rw [e1]
  exact TopCat.Presheaf.germ_stalkSpecializes_apply X.presheaf (U := ⊤)
    (y := E.genericPoint) trivial E.specializes_genericPoint t

private theorem ord_eq_zero_of_notMem (E : PrimeDivisor X) {x : X} (h : E.genericPoint ⤳ x)
    (t : Γ(X, ⊤)) (φ : (RationalFunctions X)ˣ)
    (hφ : ∀ Z : irreducibleComponents X, (φ : RationalFunctions X) Z =
      (X.presheaf.germ ⊤ (componentGenericPoint X Z) trivial).hom t)
    (ht : (X.presheaf.germ ⊤ x trivial).hom t ∉ primeOfSpecializes h) : E.ord φ = 0 := by
  refine E.ord_eq_zero_of_isUnit (a := (X.presheaf.stalkSpecializes h).hom
    ((X.presheaf.germ ⊤ x trivial).hom t)) ?_ ?_
  · exact (notMem_maximalIdeal).mp ht
  · rw [toComponent_stalkSpecializes_germ, hφ]

private theorem ord_eq_one_of_primeOfSpecializes_eq_span (E : PrimeDivisor X) {x : X}
    (h : E.genericPoint ⤳ x) (t : Γ(X, ⊤)) (φ : (RationalFunctions X)ˣ)
    (hφ : ∀ Z : irreducibleComponents X, (φ : RationalFunctions X) Z =
      (X.presheaf.germ ⊤ (componentGenericPoint X Z) trivial).hom t)
    (ht : primeOfSpecializes h = Ideal.span {(X.presheaf.germ ⊤ x trivial).hom t}) :
    E.ord φ = 1 := by
  haveI := E.isDiscreteValuationRing_localRing
  refine E.ord_eq_one_of_irreducible (ϖ := (X.presheaf.stalkSpecializes h).hom
    ((X.presheaf.germ ⊤ x trivial).hom t)) ?_ ?_
  · rw [IsDiscreteValuationRing.irreducible_iff_uniformizer]
    let := (X.presheaf.stalkSpecializes h).hom.toAlgebra
    have := isLocalization_stalkSpecializes h
    rw [← IsLocalization.AtPrime.map_eq_maximalIdeal (primeOfSpecializes h)
      (X.presheaf.stalk E.genericPoint), ht, Ideal.map_span, Set.image_singleton]
    rfl
  · rw [toComponent_stalkSpecializes_germ, hφ]

private theorem ord_prod {ι : Type*} (E : PrimeDivisor X) (s : Finset ι)
    (f : ι → (RationalFunctions X)ˣ) : E.ord (∏ i ∈ s, f i) = ∑ i ∈ s, E.ord (f i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih => rw [Finset.prod_insert ha, Finset.sum_insert ha, PrimeDivisor.ord_mul, ih]

end Orders

private theorem coeff_eq_zero_of_notMem_supp {Y Y' : Scheme.{u}} [IsLocallyNoetherian Y]
    [IsNormal Y] [IsLocallyNoetherian Y'] [IsNormal Y'] (g : Y' ⟶ Y) {G : Divisor Y}
    (hGc : G.IsCartier)
    {hG : ∀ Z : irreducibleComponents Y', g (componentGenericPoint Y' Z) ∉ G.supp}
    {G' : Divisor Y'} (hG' : G.IsPullback g hG G') {x : Y'} (hx : g x ∉ G.supp)
    (E : PrimeDivisor Y') (hxE : x ∈ E.support) : G'.coeff E = 0 := by
  obtain ⟨U, hxU, φ, hφ⟩ := hGc (g x)
  have hE : (E.support ∩ g ⁻¹ᵁ U).Nonempty := ⟨x, hxE, hxU⟩
  rw [hG' U φ hφ E hE]
  have hξx : E.genericPoint ⤳ x :=
    specializes_iff_mem_closure.mpr
      (by rw [← AlgebraicGeometry.PrimeDivisor.support_eq_closure]; exact hxE)
  have hc₀ξ : componentGenericPoint Y' E.component ⤳ E.genericPoint := E.specializes_genericPoint
  have hsp : g (componentGenericPoint Y' E.component) ⤳ g x :=
    g.base.hom.map_specializes (hc₀ξ.trans hξx)
  have hsp2 : g E.genericPoint ⤳ g x := g.base.hom.map_specializes hξx
  set W' := pointComponent (g (componentGenericPoint Y' E.component)) with hW'
  have hxW' : g x ∈ W'.1 :=
    hsp.mem_closed (isClosed_of_mem_irreducibleComponents _ W'.2) (mem_pointComponent _)
  obtain ⟨b, hb⟩ := hφ.exists_unit_stalk hxU hx hxW'
  set a' : (Y.presheaf.stalk (g (componentGenericPoint Y' E.component)))ˣ :=
    Units.map (Y.presheaf.stalkSpecializes hsp).hom.toMonoidHom b with ha'
  have hW'' : g (componentGenericPoint Y' E.component) ∈ W'.1 := mem_pointComponent _
  have hca : (stalkToRationalFunctions Y hW'').hom a' = (φ : RationalFunctions Y) W' := by
    rw [← hb]
    change (Y.presheaf.stalkSpecializes hsp ≫ Y.presheaf.stalkSpecializes
      ((isGenericPoint_componentGenericPoint Y W').specializes hW'')).hom b.val =
      (Y.presheaf.stalkSpecializes ((isGenericPoint_componentGenericPoint Y W').specializes
        hxW')).hom b.val
    rw [TopCat.Presheaf.stalkSpecializes_comp]
  rw [pullbackComponent_eq _ hφ (E.map_componentGenericPoint_mem g hE) hW'' a' hca]
  refine E.ordUnit_eq_zero_of_isUnit (a := (g.stalkMap E.genericPoint).hom
    ((Y.presheaf.stalkSpecializes hsp2).hom b.val)) ((b.isUnit.map _).map _) ?_
  change (Y'.presheaf.stalkSpecializes _).hom ((g.stalkMap E.genericPoint).hom _) =
    (g.stalkMap _).hom ((Y.presheaf.stalkSpecializes hsp).hom b.val)
  rw [← Scheme.Hom.stalkSpecializes_stalkMap_apply g _ _ hc₀ξ]
  congr 1
  rw [← ConcreteCategory.comp_apply, TopCat.Presheaf.stalkSpecializes_comp]

/-- A maximal irreducible subset of the preimage of a prime divisor under a smooth morphism is the
support of a prime divisor, on which the coefficient of every pull-back is that of the original. -/
private theorem exists_primeDivisor_of_maximal {Y Y' : Scheme.{u}} [IsLocallyNoetherian Y]
    [IsNormal Y] [IsLocallyNoetherian Y'] [IsNormal Y'] (g : Y' ⟶ Y) [Smooth g]
    (F : PrimeDivisor Y) {Z : Set Y'}
    (hZ : Maximal (fun W : Set Y' => IsIrreducible W ∧ W ⊆ g.base ⁻¹' F.support) Z) :
    ∃ E : PrimeDivisor Y', E.support = Z ∧
      ∀ {G : Divisor Y}, G.IsCartier →
        ∀ {hG : ∀ Z : irreducibleComponents Y', g (componentGenericPoint Y' Z) ∉ G.supp}
          {G' : Divisor Y'}, G.IsPullback g hG G' → G'.coeff E = G.coeff F := by
  have hFcl : IsClosed (g.base ⁻¹' F.support) := by
    have : IsClosed F.support := by
      rw [AlgebraicGeometry.PrimeDivisor.support_eq_closure]; exact isClosed_closure
    exact this.preimage g.base.hom.continuous
  have hZcl : IsClosed Z := isClosed_of_maximal hFcl hZ
  have hζ : IsGenericPoint hZ.1.1.genericPoint Z := hZ.1.1.isGenericPoint_genericPoint hZcl
  have hηgen : IsGenericPoint F.genericPoint F.support :=
    (AlgebraicGeometry.PrimeDivisor.support_eq_closure F).symm
  have hdim := MMP.Smooth.ringKrullDim_stalk_eq_of_isGenericPoint_of_maximal g hηgen hZ hζ
  have hcoh : Order.coheight hZ.1.1.genericPoint = 1 := by
    rw [ringKrullDim_stalk_eq_coheight, ringKrullDim_stalk_eq_coheight,
      F.coheight_genericPoint] at hdim
    exact_mod_cast hdim
  set E : PrimeDivisor Y' := AlgebraicGeometry.PrimeDivisor.ofCoheightOne _ hcoh with hE
  have hsupp : E.support = Z := by
    rw [AlgebraicGeometry.PrimeDivisor.support_eq_closure E,
      hE, AlgebraicGeometry.PrimeDivisor.genericPoint_ofCoheightOne, hζ.def]
  refine ⟨E, hsupp, ?_⟩
  intro G hGc hG G' hG'
  refine Divisor.IsPullback.coeff_eq_of_smooth_of_maximal hGc hG' ?_
  rw [hsupp]
  exact hZ

end Divisors

section Core

open CategoryTheory IsLocalRing MMP.Intersection

/-- The germ at `y'` of the function `w l`. -/
private noncomputable abbrev omega {Y' : Scheme.{u}} {r : ℕ} (y' : Y') (w : Fin r → Γ(Y', ⊤))
    (l : Fin r) : Y'.presheaf.stalk y' :=
  (Y'.presheaf.germ ⊤ y' trivial).hom (w l)

variable {Y Y' : Scheme.{u}} [IsLocallyNoetherian Y] [IsNormal Y] [IsLocallyNoetherian Y']
  [IsNormal Y'] {s r : ℕ} (G : Fin s → Divisor Y) (hGc : ∀ α, (G α).IsCartier)
  (g : Y' ⟶ Y) [Etale g] (y' : Y') (w : Fin r → Γ(Y', ⊤)) (c : Fin s → Fin r → ℕ)
  {hG : ∀ α, ∀ Z : irreducibleComponents Y', g (componentGenericPoint Y' Z) ∉ (G α).supp}
  {G' : Fin s → Divisor Y'} (hG' : ∀ α, (G α).IsPullback g (hG α) (G' α))
  (ψ : Fin r → (RationalFunctions Y')ˣ)
  (hψ : ∀ l (Z : irreducibleComponents Y'), (ψ l : RationalFunctions Y') Z =
    (Y'.presheaf.germ ⊤ (componentGenericPoint Y' Z) trivial).hom (w l))
  (hGψ : ∀ α, (G' α).IsLocalEquation ⊤ (∏ l, ψ l ^ c α l))
  (hpr : ∀ l, (Ideal.span {omega y' w l}).IsPrime)
  (hht : ∀ l, (Ideal.span {omega y' w l}).height = 1)
  (hind : ∀ l l', l ≠ l' → omega y' w l' ∉ Ideal.span {omega y' w l})

include hψ hind in
private theorem ord_psi (E : PrimeDivisor Y') (h : E.genericPoint ⤳ y') (l : Fin r)
    (hp : primeOfSpecializes h = Ideal.span {omega y' w l}) (l' : Fin r) :
    E.ord (ψ l') = if l' = l then 1 else 0 := by
  by_cases hl : l' = l
  · subst hl
    rw [if_pos rfl]
    exact ord_eq_one_of_primeOfSpecializes_eq_span E h (w l') (ψ l') (hψ l') hp
  · rw [if_neg hl]
    refine ord_eq_zero_of_notMem E h (w l') (ψ l') (hψ l') ?_
    rw [hp]
    exact hind l l' (Ne.symm hl)

include hGψ in
private theorem coeff_eq_sum (α : Fin s) (E : PrimeDivisor Y') :
    (G' α).coeff E = ∑ l, (c α l : ℤ) * E.ord (ψ l) := by
  have hmem : E.genericPoint ∈ E.support := by
    rw [AlgebraicGeometry.PrimeDivisor.support_eq_closure]; exact subset_closure rfl
  rw [hGψ α E ⟨E.genericPoint, hmem, trivial⟩, ord_prod]
  refine Finset.sum_congr rfl fun l _ => ?_
  rw [PrimeDivisor.ord_pow, nsmul_eq_mul]

include hGψ hψ hind in
private theorem coeff_eq_c (α : Fin s) (E : PrimeDivisor Y') (h : E.genericPoint ⤳ y')
    (l : Fin r) (hp : primeOfSpecializes h = Ideal.span {omega y' w l}) :
    (G' α).coeff E = c α l := by
  rw [coeff_eq_sum c ψ hGψ α E]
  simp only [ord_psi y' w ψ hψ hind E h l hp]
  simp

include hGψ hψ in
private theorem exists_mem_of_coeff_ne_zero (α : Fin s) (E : PrimeDivisor Y')
    (h : E.genericPoint ⤳ y') (hne : (G' α).coeff E ≠ 0) :
    ∃ l, c α l ≠ 0 ∧ omega y' w l ∈ primeOfSpecializes h := by
  rw [coeff_eq_sum c ψ hGψ α E] at hne
  obtain ⟨l, -, hl⟩ := Finset.exists_ne_zero_of_sum_ne_zero hne
  refine ⟨l, ?_, ?_⟩
  · intro h0
    apply hl
    simp [h0]
  · by_contra hnm
    apply hl
    rw [ord_eq_zero_of_notMem E h (w l) (ψ l) (hψ l) hnm, mul_zero]

include hpr hht in
private theorem exists_primeDivisor_of_l (l : Fin r) :
    ∃ (E : PrimeDivisor Y') (h : E.genericPoint ⤳ y'),
      primeOfSpecializes h = Ideal.span {omega y' w l} := by
  haveI := hpr l
  let q : PrimeSpectrum (Y'.presheaf.stalk y') := ⟨Ideal.span {omega y' w l}, hpr l⟩
  have hsp : Y'.fromSpecStalk y' q ⤳ y' := fromSpecStalk_specializes y' q
  have hprime : primeOfSpecializes hsp = Ideal.span {omega y' w l} :=
    comap_maximalIdeal_stalkSpecializes_fromSpecStalk y' q
  have hcoh : Order.coheight (Y'.fromSpecStalk y' q) = 1 := by
    rw [coheight_eq_height_primeOfSpecializes hsp, hprime, hht l]
  have hgen := AlgebraicGeometry.PrimeDivisor.genericPoint_ofCoheightOne _ hcoh
  have key : ∀ (ζ : Y') (_ : ζ = Y'.fromSpecStalk y' q) (h : ζ ⤳ y'),
      primeOfSpecializes h = Ideal.span {omega y' w l} := by
    rintro ζ rfl h
    exact hprime
  have hspE : (AlgebraicGeometry.PrimeDivisor.ofCoheightOne _ hcoh).genericPoint ⤳ y' := by
    rw [hgen]; exact hsp
  exact ⟨AlgebraicGeometry.PrimeDivisor.ofCoheightOne _ hcoh, hspE, key _ hgen _⟩

include hGc hG' hGψ hψ hpr hht hind in
private theorem exists_l_of_maximal (F : PrimeDivisor Y) (hF : F ∈ (∑ α, G α).support)
    {Z : Set Y'}
    (hZ : Maximal (fun W : Set Y' => IsIrreducible W ∧ W ⊆ g.base ⁻¹' F.support) Z)
    (hy'Z : y' ∈ Z) :
    ∃ (l : Fin r) (E : PrimeDivisor Y') (h : E.genericPoint ⤳ y'), E.support = Z ∧
      primeOfSpecializes h = Ideal.span {omega y' w l} ∧ ∀ α, (G α).coeff F = c α l := by
  obtain ⟨E, hEs, hcoef⟩ := exists_primeDivisor_of_maximal g F hZ
  have hyE : y' ∈ E.support := hEs ▸ hy'Z
  have h : E.genericPoint ⤳ y' :=
    specializes_iff_mem_closure.mpr (by rwa [← AlgebraicGeometry.PrimeDivisor.support_eq_closure])
  have hF' : ((∑ α, G α) F) ≠ 0 := Finsupp.mem_support_iff.mp hF
  rw [Finsupp.finset_sum_apply] at hF'
  obtain ⟨α, -, hα⟩ := Finset.exists_ne_zero_of_sum_ne_zero hF'
  have hc1 : (G' α).coeff E = (G α).coeff F := hcoef (hGc α) (hG' α)
  have hne : (G' α).coeff E ≠ 0 := by rw [hc1]; exact hα
  obtain ⟨l, -, hmem⟩ := exists_mem_of_coeff_ne_zero y' w c ψ hψ hGψ α E h hne
  have hqh : (primeOfSpecializes h).height = 1 := by
    rw [← coheight_eq_height_primeOfSpecializes h, E.coheight_genericPoint]
  have hle : Ideal.span {omega y' w l} ≤ primeOfSpecializes h :=
    (Ideal.span_singleton_le_iff_mem _).mpr hmem
  haveI := hpr l
  have heq := eq_of_le_of_height_eq_one (hht l) hqh hle
  refine ⟨l, E, h, hEs, heq.symm, fun α' => ?_⟩
  rw [← hcoef (hGc α') (hG' α'), coeff_eq_c y' w c ψ hψ hGψ hind α' E h l heq.symm]

omit [IsLocallyNoetherian Y] [IsNormal Y] [IsLocallyNoetherian Y'] [IsNormal Y'] [Etale g] in
private theorem primeOfSpecializes_congr {X : Scheme.{u}} {u' v x : X} (huv : u' = v)
    (h1 : u' ⤳ x) (h2 : v ⤳ x) : primeOfSpecializes h1 = primeOfSpecializes h2 := by
  subst huv
  rfl

omit [IsLocallyNoetherian Y] [IsNormal Y] [IsLocallyNoetherian Y'] [IsNormal Y'] [Etale g] in
private theorem genericPoint_eq_of_support_eq {X : Scheme.{u}} (E E' : PrimeDivisor X)
    (h : E.support = E'.support) : E.genericPoint = E'.genericPoint := by
  have h1 : IsGenericPoint E.genericPoint E.support :=
    (AlgebraicGeometry.PrimeDivisor.support_eq_closure E).symm
  have h2 : IsGenericPoint E'.genericPoint E'.support :=
    (AlgebraicGeometry.PrimeDivisor.support_eq_closure E').symm
  rw [h] at h1
  exact h1.eq h2

/-- The component `E_l` of `E` corresponding to `w l` is `F`. -/
private def Phi (G : Fin s → Divisor Y) (g : Y' ⟶ Y) (y' : Y') (w : Fin r → Γ(Y', ⊤))
    (l : Fin r) (F : PrimeDivisor Y) : Prop :=
  F ∈ (∑ α, G α).support ∧ g y' ∈ F.support ∧
    ∃ (E₀ : PrimeDivisor Y') (h : E₀.genericPoint ⤳ y'),
      primeOfSpecializes h = Ideal.span {omega y' w l} ∧
      Maximal (fun W : Set Y' => IsIrreducible W ∧ W ⊆ g.base ⁻¹' F.support) E₀.support

include hGc hG' hGψ hψ hpr hht hind in
private theorem coeff_of_phi {l : Fin r} {F : PrimeDivisor Y} (hΦ : Phi G g y' w l F) (α : Fin s) :
    (G α).coeff F = c α l := by
  obtain ⟨hF, -, E₀, h₀, hp₀, hmax⟩ := hΦ
  have hy'Z : y' ∈ E₀.support := by
    rw [AlgebraicGeometry.PrimeDivisor.support_eq_closure]
    exact specializes_iff_mem_closure.mp h₀
  obtain ⟨l', E, h, hEs, hpE, hcoefF⟩ :=
    exists_l_of_maximal G hGc g y' w c hG' ψ hψ hGψ hpr hht hind F hF hmax hy'Z
  have hEE : E.genericPoint = E₀.genericPoint := genericPoint_eq_of_support_eq E E₀ hEs
  have hpp : primeOfSpecializes h = primeOfSpecializes h₀ := primeOfSpecializes_congr hEE h h₀
  rw [hpE, hp₀] at hpp
  have hl : l' = l := by
    by_contra hne
    exact hind l l' (Ne.symm hne) (by rw [← hpp]; exact Ideal.subset_span rfl)
  subst hl
  exact hcoefF α

private theorem eq_of_phi {l : Fin r} {F F' : PrimeDivisor Y} (hΦ : Phi G g y' w l F)
    (hΦ' : Phi G g y' w l F') : F = F' := by
  obtain ⟨-, -, E₀, h₀, hp₀, hmax⟩ := hΦ
  obtain ⟨-, -, E₁, h₁, hp₁, hmax'⟩ := hΦ'
  have hEE : E₀.genericPoint = E₁.genericPoint :=
    eq_of_primeOfSpecializes_eq h₀ h₁ (hp₀.trans hp₁.symm)
  have hη : IsGenericPoint F.genericPoint F.support :=
    (AlgebraicGeometry.PrimeDivisor.support_eq_closure F).symm
  have hη' : IsGenericPoint F'.genericPoint F'.support :=
    (AlgebraicGeometry.PrimeDivisor.support_eq_closure F').symm
  have hζ : IsGenericPoint E₀.genericPoint E₀.support :=
    (AlgebraicGeometry.PrimeDivisor.support_eq_closure E₀).symm
  have hζ' : IsGenericPoint E₁.genericPoint E₁.support :=
    (AlgebraicGeometry.PrimeDivisor.support_eq_closure E₁).symm
  have e1 := MMP.Flat.apply_eq_of_isGenericPoint_of_maximal g hη hmax hζ
  have e2 := MMP.Flat.apply_eq_of_isGenericPoint_of_maximal g hη' hmax' hζ'
  apply AlgebraicGeometry.PrimeDivisor.genericPoint_injective
  exact e1.symm.trans (by rw [hEE]; exact e2)

include hGc hG' hGψ hψ hpr hht hind in
private theorem eq_of_phi_of_phi {l l' : Fin r} {F : PrimeDivisor Y}
    (hc : Function.Injective fun l α => c α l) (hΦ : Phi G g y' w l F)
    (hΦ' : Phi G g y' w l' F) : l = l' := by
  apply hc
  funext α
  exact_mod_cast (coeff_of_phi G hGc g y' w c hG' ψ hψ hGψ hpr hht hind hΦ α).symm.trans
    (coeff_of_phi G hGc g y' w c hG' ψ hψ hGψ hpr hht hind hΦ' α)

include hGc hG' hGψ hψ hpr hht hind in
private theorem exists_phi_of_l (hG0 : ∀ α, 0 ≤ G α) (hc₀ : ∀ l, (fun α => c α l) ≠ 0)
    (l : Fin r) : ∃ F, Phi G g y' w l F := by
  obtain ⟨E₀, h₀, hp₀⟩ := exists_primeDivisor_of_l y' w hpr hht l
  obtain ⟨α, hα⟩ : ∃ α, c α l ≠ 0 := by
    by_contra hcon
    push Not at hcon
    exact hc₀ l (funext hcon)
  have hcoef : (G' α).coeff E₀ = c α l := coeff_eq_c y' w c ψ hψ hGψ hind α E₀ h₀ l hp₀
  have hgen : E₀.genericPoint ∈ E₀.support := by
    rw [AlgebraicGeometry.PrimeDivisor.support_eq_closure]; exact subset_closure rfl
  have hsupp : g E₀.genericPoint ∈ (G α).supp := by
    by_contra hnot
    have := coeff_eq_zero_of_notMem_supp g (hGc α) (hG' α) hnot E₀ hgen
    rw [hcoef] at this
    exact hα (by exact_mod_cast this)
  obtain ⟨F, hFc, hFx⟩ := DivisorWithCoeffs.mem_supp_iff.mp hsupp
  have hFsum : F ∈ (∑ α, G α).support := by
    rw [Finsupp.mem_support_iff, Finsupp.finset_sum_apply]
    intro h0
    have hnn : ∀ β ∈ Finset.univ, 0 ≤ (G β) F := fun β _ => by
      simpa using Finsupp.le_def.mp (hG0 β) F
    exact hFc ((Finset.sum_eq_zero_iff_of_nonneg hnn).mp h0 α (Finset.mem_univ α))
  have hFcl : IsClosed F.support := by
    rw [AlgebraicGeometry.PrimeDivisor.support_eq_closure]; exact isClosed_closure
  have hyF : g y' ∈ F.support := by
    have h1 : g E₀.genericPoint ⤳ g y' := g.base.hom.map_specializes h₀
    have h2 := specializes_iff_mem_closure.mp h1
    exact closure_minimal (Set.singleton_subset_iff.mpr hFx) hFcl h2
  have hZ₀sub : E₀.support ⊆ g.base ⁻¹' F.support := by
    rw [AlgebraicGeometry.PrimeDivisor.support_eq_closure E₀]
    exact closure_minimal (Set.singleton_subset_iff.mpr hFx) (hFcl.preimage g.base.hom.continuous)
  have hirr : IsIrreducible E₀.support := by
    rw [AlgebraicGeometry.PrimeDivisor.support_eq_closure]; exact isIrreducible_singleton.closure
  obtain ⟨Z, hZ, hZ₀Z⟩ := exists_maximal_isIrreducible_superset hirr hZ₀sub
  have hy'E₀ : y' ∈ E₀.support := by
    rw [AlgebraicGeometry.PrimeDivisor.support_eq_closure]
    exact specializes_iff_mem_closure.mp h₀
  obtain ⟨l', E, h, hEs, hpE, -⟩ :=
    exists_l_of_maximal G hGc g y' w c hG' ψ hψ hGψ hpr hht hind F hFsum hZ (hZ₀Z hy'E₀)
  have hE₀E : E.genericPoint ⤳ E₀.genericPoint := by
    rw [specializes_iff_mem_closure, ← AlgebraicGeometry.PrimeDivisor.support_eq_closure E, hEs]
    exact hZ₀Z hgen
  have hle : primeOfSpecializes h ≤ primeOfSpecializes h₀ := primeOfSpecializes_trans_le hE₀E h₀
  rw [hpE, hp₀] at hle
  have hl'l : l' = l := by
    by_contra hne
    exact hind l l' (Ne.symm hne) ((Ideal.span_singleton_le_iff_mem _).mp hle)
  subst hl'l
  have hEE : E.genericPoint = E₀.genericPoint :=
    eq_of_primeOfSpecializes_eq h h₀ (hpE.trans hp₀.symm)
  refine ⟨F, hFsum, hyF, E₀, h₀, hp₀, ?_⟩
  have : E₀.support = Z := by
    have hEE' : AlgebraicGeometry.PrimeDivisor.genericPoint E =
        AlgebraicGeometry.PrimeDivisor.genericPoint E₀ := hEE
    rw [AlgebraicGeometry.PrimeDivisor.support_eq_closure E₀, ← hEE',
      ← AlgebraicGeometry.PrimeDivisor.support_eq_closure E, hEs]
  rw [this]
  exact hZ

include hGc hG' hGψ hψ hpr hht hind in
private theorem exists_phi_of_mem (F : PrimeDivisor Y) (hF : F ∈ (∑ α, G α).support)
    (hyF : g y' ∈ F.support) : ∃ l, Phi G g y' w l F := by
  have hFcl : IsClosed F.support := by
    rw [AlgebraicGeometry.PrimeDivisor.support_eq_closure]; exact isClosed_closure
  obtain ⟨Z, hZ, hyZ⟩ := exists_maximal_isIrreducible_superset
    (isIrreducible_singleton (x := y')) (T := {y'}) (C := g.base ⁻¹' F.support)
    (Set.singleton_subset_iff.mpr hyF)
  obtain ⟨l, E, h, hEs, hpE, -⟩ :=
    exists_l_of_maximal G hGc g y' w c hG' ψ hψ hGψ hpr hht hind F hF hZ (hyZ rfl)
  exact ⟨l, hF, hyF, E, h, hpE, hEs ▸ hZ⟩

omit [IsLocallyNoetherian Y] [IsNormal Y] [IsLocallyNoetherian Y'] [IsNormal Y'] [Etale g] in
private theorem mem_zeroLocus_iff_germ {X : Scheme.{u}} (t : Γ(X, ⊤)) (x : X) :
    x ∈ X.zeroLocus {t} ↔
      (X.presheaf.germ ⊤ x trivial).hom t ∈ maximalIdeal (X.presheaf.stalk x) := by
  rw [Scheme.zeroLocus_singleton, Set.mem_compl_iff, SetLike.mem_coe,
    Scheme.mem_basicOpen _ _ x (by trivial), mem_maximalIdeal, mem_nonunits_iff]

omit [IsLocallyNoetherian Y] [IsNormal Y] [IsLocallyNoetherian Y'] [IsNormal Y'] [Etale g] in
private theorem isClosed_zeroLocus_singleton {X : Scheme.{u}} (t : Γ(X, ⊤)) :
    IsClosed (X.zeroLocus {t}) := by
  rw [Scheme.zeroLocus_singleton]
  exact (X.basicOpen t).isOpen.isClosed_compl

omit [IsLocallyNoetherian Y] [IsNormal Y] [IsLocallyNoetherian Y'] [IsNormal Y'] [Etale g] in
private theorem mem_zeroLocus_prod_iff {X : Scheme.{u}} {ι : Type*} [Fintype ι]
    (t : ι → Γ(X, ⊤)) (x : X) :
    x ∈ X.zeroLocus {∏ i, t i} ↔ ∃ i, x ∈ X.zeroLocus {t i} := by
  simp only [mem_zeroLocus_iff_germ, map_prod]
  rw [Ideal.IsPrime.prod_mem_iff]
  simp

include hGc hG' hGψ hψ hpr hht hind in
private theorem exists_open_of_phi (hc : Function.Injective fun l α => c α l) {l : Fin r}
    {F : PrimeDivisor Y} (hΦ : Phi G g y' w l F) :
    ∃ U : Y'.Opens, y' ∈ U ∧
      g.base ⁻¹' F.support ∩ (U : Set Y') = Y'.zeroLocus {w l} ∩ (U : Set Y') := by
  obtain ⟨hF, -, E₀, h₀, hp₀, hmax⟩ := id hΦ
  have hFcl : IsClosed F.support := by
    rw [AlgebraicGeometry.PrimeDivisor.support_eq_closure]; exact isClosed_closure
  have hCcl : IsClosed (g.base ⁻¹' F.support) := hFcl.preimage g.base.hom.continuous
  have hsuppE₀ : E₀.support = closure {E₀.genericPoint} :=
    AlgebraicGeometry.PrimeDivisor.support_eq_closure E₀
  have hZV : E₀.support ⊆ Y'.zeroLocus {w l} := by
    rw [hsuppE₀]
    refine closure_minimal (Set.singleton_subset_iff.mpr ?_) (isClosed_zeroLocus_singleton _)
    rw [mem_zeroLocus_iff_germ]
    have : omega y' w l ∈ primeOfSpecializes h₀ := by
      rw [hp₀]; exact Ideal.subset_span rfl
    have h1 : (Y'.presheaf.stalkSpecializes h₀).hom (omega y' w l) ∈ maximalIdeal _ := this
    have h2 : (Y'.presheaf.stalkSpecializes h₀).hom (omega y' w l) =
        (Y'.presheaf.germ ⊤ E₀.genericPoint trivial).hom (w l) :=
      TopCat.Presheaf.germ_stalkSpecializes_apply Y'.presheaf (U := ⊤) (y := y') trivial h₀ (w l)
    rwa [h2] at h1
  obtain ⟨U₁, hy₁, hU₁⟩ := exists_isOpen_inter_eq hCcl hmax.1.2 y' (fun T hT hTcl hTC hyT => by
    obtain ⟨Z'', hZ'', hTZ''⟩ := exists_maximal_isIrreducible_superset hT hTC
    obtain ⟨l'', E, h, hEs, hpE, hcoefF⟩ :=
      exists_l_of_maximal G hGc g y' w c hG' ψ hψ hGψ hpr hht hind F hF hZ'' (hTZ'' hyT)
    have hll : l'' = l := by
      apply hc
      funext α
      exact_mod_cast (hcoefF α).symm.trans
        (coeff_of_phi G hGc g y' w c hG' ψ hψ hGψ hpr hht hind hΦ α)
    subst hll
    have hEE : E.genericPoint = E₀.genericPoint :=
      eq_of_primeOfSpecializes_eq h h₀ (hpE.trans hp₀.symm)
    have : E.support = E₀.support := by
      have hEE' : AlgebraicGeometry.PrimeDivisor.genericPoint E =
          AlgebraicGeometry.PrimeDivisor.genericPoint E₀ := hEE
      rw [AlgebraicGeometry.PrimeDivisor.support_eq_closure E,
        AlgebraicGeometry.PrimeDivisor.support_eq_closure E₀, hEE']
    rw [← this, hEs]
    exact hTZ'')
  obtain ⟨U₂, hy₂, hU₂⟩ := exists_isOpen_inter_eq (isClosed_zeroLocus_singleton (w l)) hZV y'
    (fun T hT hTcl hTC hyT => by
      set ξ := hT.genericPoint with hξ
      have hξT : IsGenericPoint ξ T := hT.isGenericPoint_genericPoint hTcl
      have hξy : ξ ⤳ y' := by
        rw [specializes_iff_mem_closure, hξT.def]; exact hyT
      have hξmem : ξ ∈ Y'.zeroLocus {w l} := hTC hξT.mem
      rw [mem_zeroLocus_iff_germ] at hξmem
      have hωξ : omega y' w l ∈ primeOfSpecializes hξy := by
        have h2 : (Y'.presheaf.stalkSpecializes hξy).hom (omega y' w l) =
            (Y'.presheaf.germ ⊤ ξ trivial).hom (w l) :=
          TopCat.Presheaf.germ_stalkSpecializes_apply Y'.presheaf (U := ⊤) (y := y') trivial hξy
            (w l)
        show (Y'.presheaf.stalkSpecializes hξy).hom (omega y' w l) ∈ maximalIdeal _
        rwa [h2]
      have hle : primeOfSpecializes h₀ ≤ primeOfSpecializes hξy := by
        rw [hp₀]; exact (Ideal.span_singleton_le_iff_mem _).mpr hωξ
      have hsp := specializes_of_primeOfSpecializes_le h₀ hξy hle
      have hξE : ξ ∈ E₀.support := by
        rw [hsuppE₀]; exact specializes_iff_mem_closure.mp hsp
      rw [← hξT.def]
      exact closure_minimal (Set.singleton_subset_iff.mpr hξE)
        (by rw [hsuppE₀]; exact isClosed_closure))
  refine ⟨U₁ ⊓ U₂, ⟨hy₁, hy₂⟩, ?_⟩
  ext x
  constructor
  · rintro ⟨hxC, hx1, hx2⟩
    have : x ∈ E₀.support := (hU₁.subset ⟨hxC, hx1⟩).1
    exact ⟨hZV this, hx1, hx2⟩
  · rintro ⟨hxV, hx1, hx2⟩
    have : x ∈ E₀.support := (hU₂.subset ⟨hxV, hx2⟩).1
    exact ⟨hmax.1.2 this, hx1, hx2⟩

end Core

private theorem exists_regular_parameters {k : Type u} [Field k] [IsAlgClosed k] {Y' : Scheme.{u}}
    [IsLocallyNoetherian Y'] {n : Type u} [Finite n] (e : Y' ⟶ 𝔸(n; Spec (.of k))) [Etale e]
    (y' : Y') (hy' : IsClosed ({y'} : Set Y')) {r : ℕ} (ι : Fin r → n)
    (hι : Function.Injective ι) (w : Fin r → Γ(Y', ⊤))
    (hwe : ∀ l, w l = e.appTop (AffineSpace.coord (Spec (.of k)) (ι l)))
    (hw : ∀ l, y' ∈ Y'.zeroLocus {w l}) :
    (∀ l, (Ideal.span {omega y' w l}).IsPrime) ∧
      (∀ l, (Ideal.span {omega y' w l}).height = 1) ∧
      ∀ l l', l ≠ l' → omega y' w l' ∉ Ideal.span {omega y' w l} := by
  obtain ⟨m, z, hz, hzl⟩ := exists_rsop_of_etale_chart e y' hy' ι hι
    (fun l => by rw [← hwe l]; exact hw l)
  have hωz : ∀ l, omega y' w l = z (Fin.castAdd m l) := by
    intro l
    show (Y'.presheaf.germ ⊤ y' trivial).hom (w l) = _
    rw [hwe l]
    exact (hzl l).symm
  have hrs := fun l : Fin r => rsop_span_singleton hz (Fin.castAdd m l)
  refine ⟨fun l => ?_, fun l => ?_, fun l l' hne => ?_⟩
  · rw [hωz]; exact (hrs l).1
  · rw [hωz]; exact (hrs l).2.1
  · rw [hωz, hωz]
    exact (hrs l).2.2 _ (fun h => hne (Fin.castAdd_injective _ _ h))

private theorem exists_open_avoiding {Y Y' : Scheme.{u}} [IsLocallyNoetherian Y] [IsNormal Y]
    {r : ℕ} (g : Y' ⟶ Y) (y' : Y') (S : Finset (PrimeDivisor Y)) (U₁ : Fin r → Y'.Opens)
    (hyU₁ : ∀ l, y' ∈ U₁ l) (hS : ∀ F' ∈ S, g y' ∉ F'.support) :
    ∃ U : Y'.Opens, y' ∈ U ∧ (∀ l, (U : Set Y') ⊆ (U₁ l : Set Y')) ∧
      ∀ F' ∈ S, ∀ x ∈ (U : Set Y'), g x ∉ F'.support := by
  have hopen : IsOpen ((⋃ F' ∈ S, g.base ⁻¹' F'.support)ᶜ) := by
    refine (Set.Finite.isClosed_biUnion S.finite_toSet fun F' _ => ?_).isOpen_compl
    have : IsClosed F'.support := by
      rw [AlgebraicGeometry.PrimeDivisor.support_eq_closure]; exact isClosed_closure
    exact this.preimage g.base.hom.continuous
  let U : Y'.Opens := ⟨(⋂ l, (U₁ l : Set Y')) ∩ (⋃ F' ∈ S, g.base ⁻¹' F'.support)ᶜ,
    (isOpen_iInter_of_finite fun l => (U₁ l).isOpen).inter hopen⟩
  have hyU : y' ∈ U := by
    refine ⟨Set.mem_iInter.mpr hyU₁, ?_⟩
    simp only [Set.mem_compl_iff, Set.mem_iUnion, Set.mem_preimage, exists_prop, not_exists,
      not_and]
    intro F' hF' hy'F'
    exact hS F' hF' hy'F'
  exact ⟨U, hyU, fun l x hx => Set.mem_iInter.mp hx.1 l,
    fun F' hF' x hx hgx => hx.2 (Set.mem_iUnion₂.mpr ⟨F', hF', hgx⟩)⟩

end LocalComponentsAux

/-- **Local components of a divisor with monomial étale-local data.** Let `G_1, …, G_s` be
effective Cartier divisors on a normal locally Noetherian scheme `Y`, `y ∈ Y` closed,
`g : Y' ⟶ Y` étale with `g(y') = y`, `e : Y' ⟶ 𝔸^n_k` étale, and `w_l = e^*u_{ι(l)}` for
distinct coordinates `u_{ι(1)}, …, u_{ι(r)}` vanishing at `e(y')`. If `c ∈ ℕ^{s×r}` has pairwise
distinct nonzero columns and `g^*G_α = ∑_l c_{αl} div(w_l)` for every `α`, then there are an open
`Y'_0 ∋ y'` and a bijection `l ↦ E_l` onto the prime divisors of `E = Supp(∑_α G_α)` through `y`
such that `g⁻¹(E_l) ∩ Y'_0 = V(w_l) ∩ Y'_0` and `g⁻¹(E) ∩ Y'_0 = V(w_1 ⋯ w_r) ∩ Y'_0`. -/
@[mmp "lem_tsr_ak_local_components"]
public theorem exists_bijective_preimage_support_inter_eq_zeroLocus_inter
    {k : Type u} [Field k] [IsAlgClosed k]
    {Y Y' : Scheme.{u}} [IsLocallyNoetherian Y] [IsNormal Y] [IsLocallyNoetherian Y']
    [IsNormal Y'] {s r : ℕ} (G : Fin s → Divisor Y) (hGc : ∀ α, (G α).IsCartier)
    (hG0 : ∀ α, 0 ≤ G α) (y : Y) (hy : IsClosed {y}) (g : Y' ⟶ Y) [Etale g] (y' : Y')
    (hgy : g.base y' = y) {n : Type u} [Finite n] (e : Y' ⟶ 𝔸(n; Spec (.of k))) [Etale e]
    (ι : Fin r → n) (hι : Function.Injective ι) (w : Fin r → Γ(Y', ⊤))
    (hwe : ∀ l, w l = e.appTop (AffineSpace.coord (Spec (.of k)) (ι l)))
    (hw : ∀ l, y' ∈ Y'.zeroLocus {w l}) (c : Fin s → Fin r → ℕ)
    (hc₀ : ∀ l, (fun α => c α l) ≠ 0) (hc : Function.Injective fun l α => c α l)
    (hG : ∀ α, ∀ Z : irreducibleComponents Y', g (componentGenericPoint Y' Z) ∉ (G α).supp)
    (G' : Fin s → Divisor Y') (hG' : ∀ α, (G α).IsPullback g (hG α) (G' α))
    (ψ : Fin r → (RationalFunctions Y')ˣ)
    (hψ : ∀ l (Z : irreducibleComponents Y'), (ψ l : RationalFunctions Y') Z =
      (Y'.presheaf.germ ⊤ (componentGenericPoint Y' Z) trivial).hom (w l))
    (hGψ : ∀ α, (G' α).IsLocalEquation ⊤ (∏ l, ψ l ^ c α l)) :
    ∃ U : Y'.Opens, y' ∈ U ∧
      ∃ E : Fin r → {F : PrimeDivisor Y // F ∈ (∑ α, G α).support ∧ y ∈ F.support},
        Function.Bijective E ∧
        (∀ l, g.base ⁻¹' (E l).1.support ∩ U = Y'.zeroLocus {w l} ∩ U) ∧
        g.base ⁻¹' ((∑ α, G α).supp : Set Y) ∩ U = Y'.zeroLocus {∏ l, w l} ∩ U := by
  classical
  have hy' : IsClosed ({y'} : Set Y') :=
    LocalComponentsAux.isClosed_singleton_of_etale g y' (by rw [hgy]; exact hy)
  obtain ⟨hpr, hht, hind⟩ := LocalComponentsAux.exists_regular_parameters e y' hy' ι hι w hwe hw
  have hΦ : ∀ l, ∃ F, LocalComponentsAux.Phi G g y' w l F :=
    LocalComponentsAux.exists_phi_of_l G hGc g y' w c hG' ψ hψ hGψ hpr hht hind hG0 hc₀
  choose F hF using hΦ
  have hyF : ∀ l, y ∈ (F l).support := fun l => hgy ▸ (hF l).2.1
  let E : Fin r → {F : PrimeDivisor Y // F ∈ (∑ α, G α).support ∧ y ∈ F.support} :=
    fun l => ⟨F l, (hF l).1, hyF l⟩
  have hEbij : Function.Bijective E := by
    refine ⟨fun l l' h => ?_, ?_⟩
    · have h1 : F l = F l' := congrArg Subtype.val h
      have h2 : LocalComponentsAux.Phi G g y' w l' (F l) := h1 ▸ hF l'
      exact LocalComponentsAux.eq_of_phi_of_phi G hGc g y' w c hG' ψ hψ hGψ hpr hht hind hc
        (hF l) h2
    · rintro ⟨F', hF's, hyF'⟩
      obtain ⟨l, hl⟩ := LocalComponentsAux.exists_phi_of_mem G hGc g y' w c hG' ψ hψ hGψ hpr hht
        hind F' hF's (by rw [hgy]; exact hyF')
      exact ⟨l, Subtype.ext (LocalComponentsAux.eq_of_phi G g y' w (hF l) hl)⟩
  choose U₁ hyU₁ hU₁ using fun l => LocalComponentsAux.exists_open_of_phi G hGc g y' w c hG'
    ψ hψ hGψ hpr hht hind hc (hF l)
  obtain ⟨U, hyU, hUU₁, hU₃⟩ := LocalComponentsAux.exists_open_avoiding g y'
    ((∑ α, G α).support.filter (fun F' => g y' ∉ F'.support)) U₁ hyU₁
    (fun F' hF' => (Finset.mem_filter.mp hF').2)
  refine ⟨U, hyU, E, hEbij, fun l => ?_, ?_⟩
  · ext x
    exact ⟨fun ⟨hx1, hxU⟩ => ⟨((hU₁ l).subset ⟨hx1, hUU₁ l hxU⟩).1, hxU⟩,
      fun ⟨hx1, hxU⟩ => ⟨((hU₁ l).superset ⟨hx1, hUU₁ l hxU⟩).1, hxU⟩⟩
  · ext x
    constructor
    · rintro ⟨hx1, hxU⟩
      have hx1' : g x ∈ ((∑ α, G α).supp : Set Y) := hx1
      rw [DivisorWithCoeffs.coe_supp] at hx1'
      obtain ⟨F', hF's, hgx⟩ := Set.mem_iUnion₂.mp hx1'
      by_cases hyF' : g y' ∈ F'.support
      · obtain ⟨l, hl⟩ := LocalComponentsAux.exists_phi_of_mem G hGc g y' w c hG' ψ hψ hGψ hpr
          hht hind F' hF's hyF'
        have hFl : F l = F' := LocalComponentsAux.eq_of_phi G g y' w (hF l) hl
        have hxV : x ∈ Y'.zeroLocus {w l} :=
          ((hU₁ l).subset ⟨by rw [hFl]; exact hgx, hUU₁ l hxU⟩).1
        exact ⟨(LocalComponentsAux.mem_zeroLocus_prod_iff w x).mpr ⟨l, hxV⟩, hxU⟩
      · exact (hU₃ F' (Finset.mem_filter.mpr ⟨hF's, hyF'⟩) x hxU hgx).elim
    · rintro ⟨hxP, hxU⟩
      obtain ⟨l, hxl⟩ := (LocalComponentsAux.mem_zeroLocus_prod_iff w x).mp hxP
      have hxg : x ∈ g.base ⁻¹' (F l).support :=
        ((hU₁ l).superset ⟨hxl, hUU₁ l hxU⟩).1
      exact ⟨DivisorWithCoeffs.support_subset_supp
        (Finsupp.mem_support_iff.mp (hF l).1) hxg, hxU⟩

end MMP.Mori
