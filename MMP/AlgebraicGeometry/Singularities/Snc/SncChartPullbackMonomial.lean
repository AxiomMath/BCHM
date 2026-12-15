module
public import MMP.AlgebraicGeometry.Singularities.Snc.SncChart

/-!
# Pull-backs of snc coordinates are monomial

Let `B` and `B'` be schemes over a field `k`, let `D_B` be a divisor on `B`, let `(B', D_{B'})` be
an snc pair and let `g : B' ⟶ B` be a morphism with `g⁻¹(Supp D_B) ⊆ Supp D_{B'}`. Let
`(q : V ⟶ B, b_V, z, i)` be an snc chart of `(B, D_B)` at a point `b ∈ B` with `n` coordinates and
`(q' : V' ⟶ B', b'_V, z', i')` an snc chart of `(B', D_{B'})` at a point `b' ∈ B'` with `n'`
coordinates, and let `r : V' ⟶ V` satisfy `q ∘ r = g ∘ q'` and `r(b'_V) = b_V`. Then on some affine
open neighbourhood `V'_0` of `b'_V` every pulled-back coordinate is a monomial in the `z'_l` times
a unit: `r^* z_j = u_j ∏_l z'_l ^ h_{jl}` with `h_{jl} ≥ 0` and `u_j ∈ 𝒪(V'_0)ˣ`.

## Main results

* `IsSNCChart.exists_appTop_eq_unit_mul_prod_pow`: the pull-backs `r^* z_j` are, near `b'_V`,
  units times monomials in the coordinates `z'_l`.

## Implementation notes

* The pull-back `r^* z_j` is `r.appTop (z j) : Γ(V', ⊤)`; it and the `z'_l` are restricted to
  `V'_0` along `V'.presheaf.map (homOfLE le_top).op`.
* Only `(B', D_{B'})` is required to be an snc pair, the base points `b` and `b'` need not be
  closed, and `g` need not be a morphism over `k`.
* The proof is local algebra at `b'_V`. Since the coordinates `z'` define a smooth morphism
  `V' ⟶ 𝔸^{n'}`, each `V(z'_l)` is smooth over `k`, so the local ring `𝒪_{V',b'_V}` is a regular
  Noetherian domain in which every `z'_l` generates a nonzero prime ideal. The zero locus of
  `r^* z_j` lies in `V(z'_1 ⋯ z'_{n'})`, so every prime divisor of `r^* z_j` is one of the
  `(z'_l)`, and Noetherian induction (using Krull's principal ideal theorem) writes `r^* z_j` as a
  unit times a monomial in the `z'_l` in `𝒪_{V',b'_V}`. The identity is then spread out to a
  principal affine open neighbourhood of `b'_V`.

## References

* [D. Abramovich, K. Karu, *Weak semistable reduction in characteristic 0*]
-/

open CategoryTheory AlgebraicGeometry Opposite

universe u

namespace MMP

open MMP.Mori

section Algebra

/-- Noetherian induction: an element of a Noetherian domain all of whose prime divisors are
among given nonzero principal primes is a unit times a monomial in them. -/
private lemma exists_eq_unit_mul_prod_pow_of_forall_prime {O : Type*} [CommRing O] [IsDomain O]
    [IsNoetherianRing O] {ι : Type*} [Fintype ι] [DecidableEq ι] (z : ι → O) (hz0 : ∀ l, z l ≠ 0)
    (hzp : ∀ l, (Ideal.span {z l}).IsPrime) (f : O)
    (hf : ∀ P : Ideal O, P.IsPrime → f ∈ P → ∃ l, z l ∈ P) :
    ∃ (u : Oˣ) (h : ι → ℕ), f = u * ∏ l, z l ^ h l := by
  suffices H : ∀ I : Ideal O, ∀ f : O, Ideal.span {f} = I →
      (∀ P : Ideal O, P.IsPrime → f ∈ P → ∃ l, z l ∈ P) →
      ∃ (u : Oˣ) (h : ι → ℕ), f = u * ∏ l, z l ^ h l from
    H _ f rfl hf
  intro I
  induction I using WellFoundedGT.induction with
  | _ I ih =>
    intro f hfI hf
    by_cases hu : IsUnit f
    · obtain ⟨u, rfl⟩ := hu
      exact ⟨u, fun _ => 0, by simp⟩
    · have hf0 : f ≠ 0 := by
        rintro rfl
        obtain ⟨l, hl⟩ := hf ⊥ inferInstance (Ideal.zero_mem _)
        exact hz0 l (by simpa using hl)
      obtain ⟨M, hM, hfM⟩ := Ideal.exists_le_maximal (Ideal.span {f})
        (by rwa [Ne, Ideal.span_singleton_eq_top])
      obtain ⟨P, hP, hPM⟩ := Ideal.exists_minimalPrimes_le hfM
      have hPp : P.IsPrime := hP.1.1
      have hfP : f ∈ P := hP.1.2 (Ideal.mem_span_singleton_self f)
      obtain ⟨l, hl⟩ := hf P hPp hfP
      have hle : Ideal.span {z l} ≤ P := by rwa [Ideal.span_singleton_le_iff_mem]
      have hQ := hzp l
      have hh1 : 1 ≤ (Ideal.span {z l}).height :=
        Ideal.one_le_height_span_singleton_of_mem_nonZeroDivisors
          (mem_nonZeroDivisors_of_ne_zero (hz0 l))
      have hP1 : P.height ≤ 1 :=
        Ideal.height_le_one_of_isPrincipal_of_mem_minimalPrimes (Ideal.span {f}) P hP
      have heq : Ideal.span {z l} = P := by
        by_contra hne
        have hlt : Ideal.span {z l} < P := lt_of_le_of_ne hle hne
        have := Ideal.height_add_one_le_of_lt_of_isPrime hlt
        have h2 : (2 : ℕ∞) ≤ P.height := by
          refine le_trans ?_ this
          calc (2 : ℕ∞) = 1 + 1 := one_add_one_eq_two.symm
            _ ≤ _ := by gcongr
        have := h2.trans hP1
        norm_num at this
      rw [← heq] at hfP
      obtain ⟨f₁, hf₁⟩ := Ideal.mem_span_singleton'.mp hfP
      have hzl : ¬ IsUnit (z l) := by
        intro hzu
        exact hQ.ne_top (Ideal.span_singleton_eq_top.mpr hzu)
      have hlt : I < Ideal.span {f₁} := by
        rw [← hfI]
        refine lt_of_le_of_ne ?_ ?_
        · rw [Ideal.span_singleton_le_span_singleton]
          exact ⟨z l, hf₁.symm⟩
        · intro heq'
          have : f₁ ∈ Ideal.span {f} := heq' ▸ Ideal.mem_span_singleton_self f₁
          obtain ⟨c, hc⟩ := Ideal.mem_span_singleton'.mp this
          have : f₁ * (z l * c) = f₁ * 1 := by linear_combination c * hf₁ + hc
          have hf₁0 : f₁ ≠ 0 := by
            rintro rfl
            apply hf0
            rw [← hf₁]; ring
          have := mul_left_cancel₀ hf₁0 this
          exact hzl (isUnit_iff_exists_inv.mpr ⟨_, this⟩)
      have hf₁P : ∀ P : Ideal O, P.IsPrime → f₁ ∈ P → ∃ l, z l ∈ P := by
        intro Q hQp hfQ
        exact hf Q hQp (hf₁ ▸ Ideal.mul_mem_right _ _ hfQ)
      obtain ⟨u, h, hu⟩ := ih _ hlt f₁ rfl hf₁P
      refine ⟨u, fun j => h j + if j = l then 1 else 0, ?_⟩
      have : ∏ j, z j ^ (h j + if j = l then 1 else 0) = (∏ j, z j ^ h j) * z l := by
        simp_rw [pow_add, Finset.prod_mul_distrib]
        congr 1
        simp [pow_ite]
      rw [this, ← hf₁, hu]
      ring

/-- If the localization of `A/(z)` at a prime over `𝔭` is a domain, then `(z)` is a prime ideal
of the localization `A_𝔭`. -/
private lemma isPrime_span_algebraMap_of_isDomain {A S O T : Type*} [CommRing A] [CommRing S]
    [CommRing O] [CommRing T] [Algebra A O] [Algebra S T] (π : A →+* S)
    (hπ : Function.Surjective π) (z : A) (hker : RingHom.ker π = Ideal.span {z})
    (𝔭 : Ideal A) [𝔭.IsPrime] (q : Ideal S) [q.IsPrime] (hq : q.comap π = 𝔭)
    [IsLocalization.AtPrime O 𝔭] [IsLocalization.AtPrime T q] [IsDomain T] :
    (Ideal.span {algebraMap A O z}).IsPrime := by
  classical
  let g : A →+* T := (algebraMap S T).comp π
  have hg : ∀ y : 𝔭.primeCompl, IsUnit (g y) := by
    intro y
    refine IsLocalization.map_units T (⟨π y, ?_⟩ : q.primeCompl)
    intro hy
    have : (y : A) ∈ q.comap π := hy
    rw [hq] at this
    exact y.2 this
  let φ : O →+* T := IsLocalization.lift hg
  have hker' : RingHom.ker φ = Ideal.span {algebraMap A O z} := by
    apply le_antisymm
    · intro x hx
      obtain ⟨a, s, hxs⟩ := IsLocalization.exists_mk'_eq 𝔭.primeCompl x
      subst hxs
      have hx' : φ (IsLocalization.mk' O a s) = 0 := hx
      have hga : g a = 0 := by
        have := (IsLocalization.lift_mk'_spec (S := O) (P := T) hg a 0 s).mp hx'
        simpa using this
      obtain ⟨m, hm⟩ := (IsLocalization.map_eq_zero_iff q.primeCompl T (π a)).mp hga
      obtain ⟨m₀, hm₀⟩ := hπ (m : S)
      have hm₀𝔭 : m₀ ∈ 𝔭.primeCompl := by
        intro h
        apply m.2
        rw [← hm₀]
        have : m₀ ∈ q.comap π := by rw [hq]; exact h
        exact this
      have hmem : m₀ * a ∈ RingHom.ker π := by
        rw [RingHom.mem_ker, map_mul, hm₀]; exact hm
      rw [hker] at hmem
      obtain ⟨c, hc⟩ := Ideal.mem_span_singleton'.mp hmem
      have hu : IsUnit (algebraMap A O m₀ * algebraMap A O s) :=
        (IsLocalization.map_units O (⟨m₀, hm₀𝔭⟩ : 𝔭.primeCompl)).mul
          (IsLocalization.map_units O s)
      obtain ⟨w, hw⟩ := hu.exists_right_inv
      have h1 : IsLocalization.mk' O a s * algebraMap A O s = algebraMap A O a :=
        IsLocalization.mk'_spec O a s
      have h2 : IsLocalization.mk' O a s =
          algebraMap A O c * algebraMap A O z * w := by
        calc IsLocalization.mk' O a s
            = IsLocalization.mk' O a s * (algebraMap A O m₀ * algebraMap A O s) * w := by
              rw [mul_assoc, hw, mul_one]
          _ = algebraMap A O (m₀ * a) * w := by
              rw [map_mul, ← h1]; ring
          _ = _ := by rw [← hc]; simp
      rw [h2]
      exact Ideal.mul_mem_right _ _ (Ideal.mul_mem_left _ _ (Ideal.mem_span_singleton_self _))
    · rw [Ideal.span_singleton_le_iff_mem, RingHom.mem_ker]
      have : φ (algebraMap A O z) = g z := IsLocalization.lift_eq hg z
      rw [this]
      show algebraMap S T (π z) = 0
      have : π z = 0 := by
        rw [← RingHom.mem_ker, hker]; exact Ideal.mem_span_singleton_self z
      rw [this, map_zero]
  rw [← hker']
  exact RingHom.ker_isPrime φ

/-- Quotienting a formally smooth algebra over a polynomial ring over `k` by a coordinate gives
a formally smooth `k`-algebra. -/
private lemma formallySmooth_quotient_span_X {k : Type*} [Field k] {ι : Type*}
    {A : Type*} [CommRing A] [Algebra k A] [Algebra (MvPolynomial ι k) A]
    [IsScalarTower k (MvPolynomial ι k) A] [Algebra.FormallySmooth (MvPolynomial ι k) A] (l : ι) :
    Algebra.FormallySmooth k
      (A ⧸ Ideal.span {algebraMap (MvPolynomial ι k) A (MvPolynomial.X l)}) := by
  classical
  refine Algebra.FormallySmooth.of_comp_surjective ?_
  intro C _ _ I hI g
  let J : Ideal A := Ideal.span {algebraMap (MvPolynomial ι k) A (MvPolynomial.X l)}
  let g₀ : A →ₐ[k] C ⧸ I := g.comp (Ideal.Quotient.mkₐ k J)
  have hg₀ : g₀ (algebraMap (MvPolynomial ι k) A (MvPolynomial.X l)) = 0 := by
    have : Ideal.Quotient.mk J (algebraMap (MvPolynomial ι k) A (MvPolynomial.X l)) = 0 :=
      Ideal.Quotient.eq_zero_iff_mem.mpr (Ideal.subset_span rfl)
    simp [g₀, this]
  have hc : ∀ i, ∃ c : C, Ideal.Quotient.mk I c =
      g₀ (algebraMap (MvPolynomial ι k) A (MvPolynomial.X i)) ∧ (i = l → c = 0) := by
    intro i
    by_cases h : i = l
    · subst h
      exact ⟨0, by simp [hg₀], fun _ => rfl⟩
    · obtain ⟨c, hc⟩ := Ideal.Quotient.mk_surjective
        (g₀ (algebraMap (MvPolynomial ι k) A (MvPolynomial.X i)))
      exact ⟨c, hc, fun h' => absurd h' h⟩
  choose c hc hcl using hc
  let π : MvPolynomial ι k →ₐ[k] C := MvPolynomial.aeval c
  have hπ : (Ideal.Quotient.mkₐ k I).comp π =
      g₀.comp (IsScalarTower.toAlgHom k (MvPolynomial ι k) A) := by
    refine MvPolynomial.algHom_ext fun i => ?_
    simp only [AlgHom.comp_apply, π, MvPolynomial.aeval_X, Ideal.Quotient.mkₐ_eq_mk, hc]
    rfl
  letI : Algebra (MvPolynomial ι k) C := π.toRingHom.toAlgebra
  haveI : IsScalarTower k (MvPolynomial ι k) C := IsScalarTower.of_algebraMap_eq fun a => by
    simp [RingHom.algebraMap_toAlgebra, π]
  let g₁ : A →ₐ[MvPolynomial ι k] C ⧸ I :=
    { g₀ with
      commutes' := fun p => by
        have := congrArg (fun F => F p) hπ
        simp only [AlgHom.comp_apply, Ideal.Quotient.mkₐ_eq_mk,
          IsScalarTower.coe_toAlgHom'] at this
        show g₀ (algebraMap (MvPolynomial ι k) A p) = Ideal.Quotient.mk I (π p)
        exact this.symm }
  obtain ⟨F, hF⟩ := Algebra.FormallySmooth.exists_lift (R := MvPolynomial ι k) (A := A) I
    ⟨2, by rw [hI]; rfl⟩ g₁
  have hFz : F (algebraMap (MvPolynomial ι k) A (MvPolynomial.X l)) = 0 := by
    rw [AlgHom.commutes]
    show π (MvPolynomial.X l) = 0
    simp [π, hcl l rfl]
  let F' : A ⧸ J →ₐ[k] C :=
    Ideal.Quotient.liftₐ J (F.restrictScalars k) (fun a ha => by
      obtain ⟨b, rfl⟩ := Ideal.mem_span_singleton'.mp ha
      simp [hFz])
  refine ⟨F', ?_⟩
  refine Ideal.Quotient.algHom_ext k (AlgHom.ext fun a => ?_)
  have := congrArg (fun F => F a) hF
  simp only [AlgHom.comp_apply, Ideal.Quotient.mkₐ_eq_mk] at this
  simp only [AlgHom.comp_apply, Ideal.Quotient.mkₐ_eq_mk, F', Ideal.Quotient.liftₐ_apply]
  exact this

/-- Localizations of a smooth algebra over a field are domains (they are regular). -/
private lemma isDomain_localization_atPrime_of_smooth {k : Type u} [Field k] {S : Type u}
    [CommRing S] [Algebra k S] [Algebra.Smooth k S] (q : Ideal S) [hq : q.IsPrime] :
    IsDomain (Localization.AtPrime q) := by
  have hs : Smooth (Spec.map (CommRingCat.ofHom (algebraMap k S))) := by
    rw [HasRingHomProperty.Spec_iff (P := @Smooth)]
    exact (RingHom.smooth_algebraMap).mpr inferInstance
  have h := isRegularLocalRing_stalk_of_smooth_over_field
    (Spec.map (CommRingCat.ofHom (algebraMap k S))) (⟨q, hq⟩ : PrimeSpectrum S)
  have e := StructureSheaf.stalkIso S (⟨q, hq⟩ : PrimeSpectrum S)
  haveI : IsRegularLocalRing (Localization.AtPrime q) :=
    @IsRegularLocalRing.of_ringEquiv _ _ h _ _ (e.symm.toRingEquiv)
  exact IsRegularLocalRing.isDomain _

/-- Spreading out an identity `f = u ∏ zᵢ ^ hᵢ` from the localization `A_𝔭` to a localization
`A_c` with `c ∉ 𝔭`. -/
private lemma exists_notMem_forall_isUnit_mul_prod {A O : Type*} [CommRing A] [CommRing O]
    [Algebra A O] (𝔭 : Ideal A) [𝔭.IsPrime] [IsLocalization.AtPrime O 𝔭]
    {ι : Type*} [Fintype ι] (z : ι → A) (f : A) (u : Oˣ) (h : ι → ℕ)
    (hf : algebraMap A O f = u * ∏ i, algebraMap A O (z i) ^ h i) :
    ∃ c : A, c ∉ 𝔭 ∧ ∀ (B : Type u) [CommRing B] (φ : A →+* B), IsUnit (φ c) →
      ∃ w : Bˣ, φ f = w * ∏ i, φ (z i) ^ h i := by
  classical
  obtain ⟨a, s, hu⟩ := IsLocalization.exists_mk'_eq 𝔭.primeCompl (u : O)
  obtain ⟨b, t, hu'⟩ := IsLocalization.exists_mk'_eq 𝔭.primeCompl ((u⁻¹ : Oˣ) : O)
  set P : A := ∏ i, z i ^ h i with hP
  have hP' : algebraMap A O P = ∏ i, algebraMap A O (z i) ^ h i := by
    simp [hP, map_prod]
  have h1 : algebraMap A O ((s : A) * f) = algebraMap A O (a * P) := by
    rw [map_mul, map_mul, hf, hP', ← hu]
    have := IsLocalization.mk'_spec O a s
    rw [← this]; ring
  obtain ⟨w, hw⟩ := (IsLocalization.eq_iff_exists 𝔭.primeCompl O).mp h1
  have h2 : algebraMap A O (a * b) = algebraMap A O ((s : A) * t) := by
    have e : (u : O) * ((u⁻¹ : Oˣ) : O) = 1 := by simp
    rw [← hu, ← hu'] at e
    have e1 := IsLocalization.mk'_spec O a s
    have e2 := IsLocalization.mk'_spec O b t
    rw [map_mul, map_mul]
    calc algebraMap A O a * algebraMap A O b
        = (IsLocalization.mk' O a s * algebraMap A O s) *
          (IsLocalization.mk' O b t * algebraMap A O t) := by rw [e1, e2]
      _ = (IsLocalization.mk' O a s * IsLocalization.mk' O b t) *
          (algebraMap A O s * algebraMap A O t) := by ring
      _ = _ := by rw [e, one_mul]
  obtain ⟨w', hw'⟩ := (IsLocalization.eq_iff_exists 𝔭.primeCompl O).mp h2
  refine ⟨(w : A) * w' * s * t, ?_, ?_⟩
  · exact 𝔭.primeCompl.mul_mem (𝔭.primeCompl.mul_mem (𝔭.primeCompl.mul_mem w.2 w'.2) s.2) t.2
  · intro B _ φ hc
    have hw_u : IsUnit (φ w) := by
      have : IsUnit (φ w * φ w' * φ s * φ t) := by simpa using hc
      exact isUnit_of_mul_isUnit_left (isUnit_of_mul_isUnit_left (isUnit_of_mul_isUnit_left this))
    have hw'_u : IsUnit (φ w') := by
      have : IsUnit (φ w * φ w' * φ s * φ t) := by simpa using hc
      have := isUnit_of_mul_isUnit_left this
      have := isUnit_of_mul_isUnit_left this
      exact isUnit_of_mul_isUnit_right this
    have hs_u : IsUnit (φ s) := by
      have : IsUnit (φ w * φ w' * φ s * φ t) := by simpa using hc
      have := isUnit_of_mul_isUnit_left this
      exact isUnit_of_mul_isUnit_right this
    have ht_u : IsUnit (φ t) := by
      have : IsUnit (φ w * φ w' * φ s * φ t) := by simpa using hc
      exact isUnit_of_mul_isUnit_right this
    have ha_u : IsUnit (φ a) := by
      have e := congrArg φ hw'
      simp only [map_mul] at e
      have : IsUnit (φ a * (φ w' * φ b)) := by
        have e2 : φ a * (φ w' * φ b) = φ w' * φ s * φ t := by
          calc φ a * (φ w' * φ b) = φ w' * (φ a * φ b) := by ring
            _ = _ := by rw [e]; ring
        rw [e2]
        exact (hw'_u.mul hs_u).mul ht_u
      exact isUnit_of_mul_isUnit_left this
    obtain ⟨ua, hua⟩ := ha_u
    obtain ⟨us, hus⟩ := hs_u
    obtain ⟨uw, huw⟩ := hw_u
    refine ⟨ua * us⁻¹, ?_⟩
    have e := congrArg φ hw
    simp only [map_mul] at e
    rw [← huw] at e
    have e' : φ s * φ f = φ a * φ P := (Units.mul_right_inj uw).mp e
    have hφP : φ P = ∏ i, φ (z i) ^ h i := by simp [hP, map_prod]
    rw [← hφP]
    rw [← hus, ← hua] at e'
    calc φ f = ((us⁻¹ : Bˣ) : B) * (↑us * φ f) := by
          rw [← mul_assoc, Units.inv_mul, one_mul]
      _ = _ := by rw [e', Units.val_mul]; ring

/-- The algebraic core: let `A` be a smooth algebra over the polynomial ring `k[xᵢ]`, `𝔭` a prime
of the domain `A` containing the images `zᵢ` of the coordinates, and `f ∈ A` such that every prime
containing `f` contains some `zᵢ`. Then, after inverting some `c ∉ 𝔭`, `f` is a unit times a
monomial in the `zᵢ`. -/
private lemma exists_isUnit_mul_prod_of_smooth {k : Type u} [Field k] {ι : Type u} [Fintype ι]
    {A : Type u} [CommRing A] [IsDomain A] [Algebra k A]
    [Algebra (MvPolynomial ι k) A] [IsScalarTower k (MvPolynomial ι k) A]
    [Algebra.Smooth (MvPolynomial ι k) A] [Module.Flat (MvPolynomial ι k) A]
    (𝔭 : Ideal A) [𝔭.IsPrime]
    (hz𝔭 : ∀ i, algebraMap (MvPolynomial ι k) A (MvPolynomial.X i) ∈ 𝔭)
    (f : A) (hf : ∀ q : Ideal A, q.IsPrime → f ∈ q →
      ∃ i, algebraMap (MvPolynomial ι k) A (MvPolynomial.X i) ∈ q) :
    ∃ (c : A) (_ : c ∉ 𝔭) (h : ι → ℕ), ∀ (B : Type u) [CommRing B] (φ : A →+* B),
      IsUnit (φ c) →
      ∃ w : Bˣ, φ f = w * ∏ i, φ (algebraMap (MvPolynomial ι k) A (MvPolynomial.X i)) ^ h i := by
  classical
  set z : ι → A := fun i => algebraMap (MvPolynomial ι k) A (MvPolynomial.X i) with hzdef
  haveI : Algebra.FinitePresentation k A :=
    Algebra.FinitePresentation.trans k (MvPolynomial ι k) A
  haveI : IsNoetherianRing A := Algebra.FiniteType.isNoetherianRing k A
  haveI hOdom : IsDomain (Localization.AtPrime 𝔭) := inferInstance
  haveI : IsNoetherianRing (Localization.AtPrime 𝔭) :=
    IsLocalization.isNoetherianRing 𝔭.primeCompl (Localization.AtPrime 𝔭) inferInstance
  have hinj : Function.Injective (algebraMap A (Localization.AtPrime 𝔭)) :=
    IsLocalization.injective _ (Ideal.primeCompl_le_nonZeroDivisors 𝔭)
  have hz0 : ∀ i, z i ≠ 0 := by
    intro i h0
    have h1 : IsSMulRegular (R := MvPolynomial ι k) (MvPolynomial ι k) (MvPolynomial.X i) :=
      IsSMulRegular.of_ne_zero (MvPolynomial.X_ne_zero i)
    have h2 := IsSMulRegular.of_flat (S := A) h1
    have h0' : algebraMap (MvPolynomial ι k) A (MvPolynomial.X i) = 0 := h0
    have := @h2 1 0 (by simp only [smul_eq_mul, h0', zero_mul])
    exact one_ne_zero this
  have hprime : ∀ i, (Ideal.span {algebraMap A (Localization.AtPrime 𝔭) (z i)}).IsPrime := by
    intro i
    have hsm : Algebra.Smooth k (A ⧸ Ideal.span {z i}) := by
      haveI := formallySmooth_quotient_span_X (k := k) (A := A) i
      haveI : Algebra.FinitePresentation k (A ⧸ Ideal.span {z i}) :=
        Algebra.FinitePresentation.quotient (Submodule.fg_span_singleton _)
      exact ⟨inferInstance, inferInstance⟩
    set q : Ideal (A ⧸ Ideal.span {z i}) := 𝔭.map (Ideal.Quotient.mk (Ideal.span {z i})) with hq
    have hJ𝔭 : Ideal.span {z i} ≤ 𝔭 := by
      rw [Ideal.span_singleton_le_iff_mem]; exact hz𝔭 i
    have hqp : q.IsPrime := by
      refine Ideal.map_isPrime_of_surjective Ideal.Quotient.mk_surjective ?_
      rwa [Ideal.mk_ker]
    have hcomap : q.comap (Ideal.Quotient.mk (Ideal.span {z i})) = 𝔭 := by
      rw [hq, Ideal.comap_map_of_surjective _ Ideal.Quotient.mk_surjective,
        ← RingHom.ker_eq_comap_bot, Ideal.mk_ker]
      exact sup_eq_left.mpr hJ𝔭
    haveI := isDomain_localization_atPrime_of_smooth (k := k) q
    exact isPrime_span_algebraMap_of_isDomain (O := Localization.AtPrime 𝔭)
      (T := Localization.AtPrime q) (Ideal.Quotient.mk (Ideal.span {z i}))
      Ideal.Quotient.mk_surjective (z i) (Ideal.mk_ker) 𝔭 q hcomap
  have hfO : ∀ P : Ideal (Localization.AtPrime 𝔭), P.IsPrime →
      algebraMap A (Localization.AtPrime 𝔭) f ∈ P →
      ∃ i, algebraMap A (Localization.AtPrime 𝔭) (z i) ∈ P := by
    intro P hP hfP
    obtain ⟨i, hi⟩ := hf (P.comap (algebraMap A (Localization.AtPrime 𝔭))) inferInstance hfP
    exact ⟨i, hi⟩
  obtain ⟨u, h, hu⟩ := exists_eq_unit_mul_prod_pow_of_forall_prime
    (fun i => algebraMap A (Localization.AtPrime 𝔭) (z i))
    (fun i => by simpa using (map_ne_zero_iff _ hinj).mpr (hz0 i)) hprime
    (algebraMap A (Localization.AtPrime 𝔭) f) hfO
  obtain ⟨c, hc, hcB⟩ := exists_notMem_forall_isUnit_mul_prod 𝔭 z f u h hu
  exact ⟨c, hc, h, hcB⟩

end Algebra

/-- A smooth morphism from an affine scheme to the affine space over `k` gives a smooth and flat
ring map from the polynomial ring, sending the variables to the pull-backs of the coordinates. -/
private lemma exists_ringHom_smooth_flat_of_smooth {k : Type u} [Field k] {ι : Type u}
    [Finite ι] {X : Scheme.{u}} [IsAffine X] (F : X ⟶ 𝔸(ι; Spec (.of k))) [Smooth F] :
    ∃ ψ : MvPolynomial ι k →+* Γ(X, ⊤), ψ.Smooth ∧ ψ.Flat ∧
      ∀ i, ψ (MvPolynomial.X i) = F.appTop (AffineSpace.coord (Spec (.of k)) i) := by
  let e : Γ(𝔸(ι; Spec (.of k)), ⊤) ≅ CommRingCat.of (MvPolynomial ι k) :=
    (Scheme.Γ.mapIso (AffineSpace.SpecIso ι (.of k)).op).symm ≪≫ Scheme.ΓSpecIso _
  have he : ∀ i, e.hom (AffineSpace.coord (Spec (.of k)) i) = MvPolynomial.X i := by
    intro i
    have h1 := AffineSpace.SpecIso_inv_appTop_coord (.of k) i
    show (Scheme.ΓSpecIso _).hom ((AffineSpace.SpecIso ι (.of k)).inv.appTop
      (AffineSpace.coord (Spec (.of k)) i)) = _
    rw [h1]
    exact (Scheme.ΓSpecIso (CommRingCat.of (MvPolynomial ι k))).inv_hom_id_apply _
  have hbij : Function.Bijective e.inv.hom := ConcreteCategory.bijective_of_isIso e.inv
  refine ⟨F.appTop.hom.comp e.inv.hom, ?_, ?_, ?_⟩
  · exact RingHom.Smooth.comp (RingHom.Smooth.of_bijective hbij)
      (HasRingHomProperty.appTop @Smooth F inferInstance)
  · exact RingHom.Flat.comp (RingHom.Flat.of_bijective hbij)
      (HasRingHomProperty.appTop @Flat F inferInstance)
  · intro i
    show F.appTop.hom (e.inv.hom (MvPolynomial.X i)) = _
    rw [← he i]
    erw [e.hom_inv_id_apply]

/-- If a point of an affine scheme lies in the zero locus of a set of global sections, then the
prime ideal corresponding to it contains that set. -/
public lemma mem_primeIdealOf_of_mem_zeroLocus {X : Scheme.{u}}
    (hU : IsAffineOpen (⊤ : X.Opens)) (x : X) (S : Set Γ(X, ⊤)) (hx : x ∈ X.zeroLocus S) :
    ∀ s ∈ S, s ∈ (hU.primeIdealOf (⟨x, trivial⟩ : (⊤ : X.Opens))).asIdeal := by
  intro s hs
  have h : hU.fromSpec (hU.primeIdealOf (⟨x, trivial⟩ : (⊤ : X.Opens))) ∈ X.zeroLocus S := by
    rw [hU.fromSpec_primeIdealOf]; exact hx
  have h2 : hU.primeIdealOf (⟨x, trivial⟩ : (⊤ : X.Opens)) ∈ PrimeSpectrum.zeroLocus S := by
    rw [← hU.fromSpec_preimage_zeroLocus]; exact h
  exact (PrimeSpectrum.mem_zeroLocus _ _).mp h2 hs

/-- Under the hypotheses of `IsSNCChart.exists_appTop_eq_unit_mul_prod_pow`, every prime of
`Γ(V', ⊤)` containing `r^* z_j` contains the product `∏ l, z' l`. -/
public theorem IsSNCChart.prod_mem_of_appTop_mem {k : Type u} [Field k]
    {B B' : Scheme.{u}} {sB : B ⟶ Spec (.of k)} {sB' : B' ⟶ Spec (.of k)}
    {D : Divisor B} {D' : Divisor B'}
    {g : B' ⟶ B} (hg : g.base ⁻¹' (D.supp : Set B) ⊆ (D'.supp : Set B'))
    {b : B} {V : Scheme.{u}} {q : V ⟶ B} {bV : V} {n : ℕ} {z : Fin n → Γ(V, ⊤)}
    {i : Fin n → {E : Mori.PrimeDivisor B // E ∈ D.support ∧ b ∈ E.support}}
    (hq : IsSNCChart sB D b q bV z i)
    {b' : B'} {V' : Scheme.{u}} {q' : V' ⟶ B'} {bV' : V'} {n' : ℕ} {z' : Fin n' → Γ(V', ⊤)}
    {i' : Fin n' → {E : Mori.PrimeDivisor B' // E ∈ D'.support ∧ b' ∈ E.support}}
    (hq' : IsSNCChart sB' D' b' q' bV' z' i')
    {r : V' ⟶ V} (hr : r ≫ q = q' ≫ g) (j : Fin n) (Q : Ideal Γ(V', ⊤)) (hQ : Q.IsPrime)
    (hfQ : r.appTop (z j) ∈ Q) : (∏ l, z' l) ∈ Q := by
  haveI := hq'.isAffine
  have hU := isAffineOpen_top V'
  let x : V' := hU.fromSpec ⟨Q, hQ⟩
  have hx : x ∈ V'.zeroLocus {r.appTop (z j)} := by
    have : (⟨Q, hQ⟩ : PrimeSpectrum Γ(V', ⊤)) ∈ PrimeSpectrum.zeroLocus {r.appTop (z j)} := by
      rw [PrimeSpectrum.mem_zeroLocus]
      simpa using hfQ
    rw [← hU.fromSpec_preimage_zeroLocus] at this
    exact this
  have h1 : r.base x ∈ V.zeroLocus {z j} := by
    have : x ∈ r.base ⁻¹' V.zeroLocus {z j} := by
      rw [Scheme.preimage_zeroLocus, Set.image_singleton]; exact hx
    exact this
  have h2 : r.base x ∈ V.zeroLocus {∏ j, z j} := by
    rw [Scheme.zeroLocus_singleton] at h1 ⊢
    intro hmem
    rw [← Finset.mul_prod_erase Finset.univ z (Finset.mem_univ j), Scheme.basicOpen_mul] at hmem
    exact h1 hmem.1
  have h3 : q.base (r.base x) ∈ (D.supp : Set B) := by
    have : r.base x ∈ q.base ⁻¹' (D.supp : Set B) := by rw [hq.preimage_supp]; exact h2
    exact this
  have e : q.base (r.base x) = g.base (q'.base x) :=
    congrArg (fun φ : V' ⟶ B => φ.base x) hr
  have h5 : x ∈ V'.zeroLocus {∏ l, z' l} := by
    have h4 : q'.base x ∈ g.base ⁻¹' (D.supp : Set B) := by
      show g.base (q'.base x) ∈ (D.supp : Set B)
      rw [← e]; exact h3
    have : q'.base x ∈ (D'.supp : Set B') := hg h4
    rw [← hq'.preimage_supp]; exact this
  have : (⟨Q, hQ⟩ : PrimeSpectrum Γ(V', ⊤)) ∈ PrimeSpectrum.zeroLocus {∏ l, z' l} := by
    rw [← hU.fromSpec_preimage_zeroLocus]; exact h5
  rw [PrimeSpectrum.mem_zeroLocus] at this
  simpa using this

/-- If `(q, b_V, z, i)` and `(q', b'_V, z', i')` are snc charts of `(B, D)` and of the snc pair
`(B', D')`, `g : B' ⟶ B` satisfies `g⁻¹(Supp D) ⊆ Supp D'`, and `r : V' ⟶ V` lifts `g`
(`r ≫ q = q' ≫ g`) with `r(b'_V) = b_V`, then on an affine open neighbourhood `V₀` of `b'_V`
each pull-back `r^* z_j` equals a unit `u_j` times `∏_l z'_l ^ h_{jl}`. -/
@[mmp "lem_tsr_snc_pullback_monomial"]
public theorem IsSNCChart.exists_appTop_eq_unit_mul_prod_pow {k : Type u} [Field k]
    {B B' : Scheme.{u}} {sB : B ⟶ Spec (.of k)} {sB' : B' ⟶ Spec (.of k)}
    {D : Divisor B} {D' : Divisor B'} (hB' : IsSNCPair sB' D')
    {g : B' ⟶ B} (hg : g.base ⁻¹' (D.supp : Set B) ⊆ (D'.supp : Set B'))
    {b : B} {V : Scheme.{u}} {q : V ⟶ B} {bV : V} {n : ℕ} {z : Fin n → Γ(V, ⊤)}
    {i : Fin n → {E : Mori.PrimeDivisor B // E ∈ D.support ∧ b ∈ E.support}}
    (hq : IsSNCChart sB D b q bV z i)
    {b' : B'} {V' : Scheme.{u}} {q' : V' ⟶ B'} {bV' : V'} {n' : ℕ} {z' : Fin n' → Γ(V', ⊤)}
    {i' : Fin n' → {E : Mori.PrimeDivisor B' // E ∈ D'.support ∧ b' ∈ E.support}}
    (hq' : IsSNCChart sB' D' b' q' bV' z' i')
    {r : V' ⟶ V} (hr : r ≫ q = q' ≫ g) (hrb : r.base bV' = bV) :
    ∃ (V₀ : V'.Opens) (_ : IsAffineOpen V₀) (_ : bV' ∈ V₀) (h : Fin n → Fin n' → ℕ)
      (u : Fin n → Γ(V', V₀)ˣ), ∀ j,
        V'.presheaf.map (homOfLE le_top : V₀ ⟶ ⊤).op (r.appTop (z j)) =
          (u j : Γ(V', V₀)) *
            ∏ l, V'.presheaf.map (homOfLE le_top : V₀ ⟶ ⊤).op (z' l) ^ h j l := by
  classical
  haveI := hq'.isAffine
  haveI := hq'.isVariety.toIsIntegral
  haveI : Nonempty (⊤ : V'.Opens) := ⟨⟨bV', trivial⟩⟩
  haveI := hq'.smooth
  obtain ⟨ψ, hψs, hψf, hψX⟩ := exists_ringHom_smooth_flat_of_smooth (ι := ULift.{u} (Fin n'))
    (X := V') (AffineSpace.homOfVector (q' ≫ sB') fun j : ULift.{u} (Fin n') ↦ z' j.down)
  have hψz : ∀ i : ULift.{u} (Fin n'), ψ (MvPolynomial.X i) = z' i.down := fun i => by
    rw [hψX]; exact AffineSpace.homOfVector_appTop_coord _ _ i
  letI : Algebra (MvPolynomial (ULift.{u} (Fin n')) k) Γ(V', ⊤) := ψ.toAlgebra
  letI : Algebra k Γ(V', ⊤) :=
    (ψ.comp (algebraMap k (MvPolynomial (ULift.{u} (Fin n')) k))).toAlgebra
  haveI : IsScalarTower k (MvPolynomial (ULift.{u} (Fin n')) k) Γ(V', ⊤) :=
    IsScalarTower.of_algebraMap_eq fun _ => rfl
  haveI : Algebra.Smooth (MvPolynomial (ULift.{u} (Fin n')) k) Γ(V', ⊤) :=
    RingHom.smooth_algebraMap.mp hψs
  haveI : Module.Flat (MvPolynomial (ULift.{u} (Fin n')) k) Γ(V', ⊤) :=
    RingHom.flat_algebraMap_iff.mp hψf
  have hU := isAffineOpen_top V'
  let 𝔭 : PrimeSpectrum Γ(V', ⊤) := hU.primeIdealOf (⟨bV', trivial⟩ : (⊤ : V'.Opens))
  haveI : 𝔭.asIdeal.IsPrime := 𝔭.isPrime
  have hzp : ∀ l, z' l ∈ 𝔭.asIdeal := fun l =>
    mem_primeIdealOf_of_mem_zeroLocus hU bV' _ hq'.mem_zeroLocus _ ⟨l, rfl⟩
  have hz𝔭 : ∀ i : ULift.{u} (Fin n'),
      algebraMap (MvPolynomial (ULift.{u} (Fin n')) k) Γ(V', ⊤) (MvPolynomial.X i) ∈
        𝔭.asIdeal := fun i => by
    show ψ (MvPolynomial.X i) ∈ _
    rw [hψz]; exact hzp _
  have hkey : ∀ j : Fin n, ∀ Q : Ideal Γ(V', ⊤), Q.IsPrime → r.appTop (z j) ∈ Q →
      ∃ i : ULift.{u} (Fin n'),
        algebraMap (MvPolynomial (ULift.{u} (Fin n')) k) Γ(V', ⊤) (MvPolynomial.X i) ∈ Q := by
    intro j Q hQ hfQ
    obtain ⟨l, -, hl⟩ := Ideal.IsPrime.prod_mem_iff.mp
      (IsSNCChart.prod_mem_of_appTop_mem hg hq hq' hr j Q hQ hfQ)
    exact ⟨⟨l⟩, by show ψ _ ∈ Q; rw [hψz]; exact hl⟩
  have hex := fun j : Fin n => exists_isUnit_mul_prod_of_smooth (k := k)
    (ι := ULift.{u} (Fin n')) 𝔭.asIdeal hz𝔭 (r.appTop (z j)) (hkey j)
  choose c hc h hB using hex
  let cc : Γ(V', ⊤) := ∏ j, c j
  have hcc : cc ∉ 𝔭.asIdeal := by
    intro hmem
    obtain ⟨j, -, hj⟩ := Ideal.IsPrime.prod_mem_iff.mp hmem
    exact hc j hj
  let V₀ : V'.Opens := V'.basicOpen cc
  have hbV : bV' ∈ V₀ := by
    by_contra hnot
    exact hcc (mem_primeIdealOf_of_mem_zeroLocus hU bV' {cc}
      (by rw [Scheme.zeroLocus_singleton]; exact hnot) cc rfl)
  let φ : Γ(V', ⊤) →+* Γ(V', V₀) := (V'.presheaf.map (homOfLE le_top : V₀ ⟶ ⊤).op).hom
  have hφ : IsUnit (φ cc) := RingedSpace.isUnit_res_basicOpen (X := V'.toRingedSpace) cc
  have hφj : ∀ j, IsUnit (φ (c j)) := fun j =>
    isUnit_of_dvd_unit (map_dvd φ (Finset.dvd_prod_of_mem c (Finset.mem_univ j))) hφ
  choose u hu using fun j => hB j Γ(V', V₀) φ (hφj j)
  refine ⟨V₀, hU.basicOpen cc, hbV, fun j l => h j ⟨l⟩, u, fun j => ?_⟩
  show φ (r.appTop (z j)) = _
  rw [hu j]
  congr 1
  refine Fintype.prod_equiv Equiv.ulift _ _ (fun i => ?_)
  show φ (ψ (MvPolynomial.X i)) ^ h j i = φ (z' i.down) ^ h j ⟨i.down⟩
  rw [hψz]

end MMP
