module
public import MMP.AlgebraicGeometry.Toroidal.LogSmooth.DenseComplBoundary
public import MMP.AlgebraicGeometry.Toroidal.LogSmooth.Normal
public import MMP.AlgebraicGeometry.Toroidal.ChartModel.LogSmooth
public import MMP.RingTheory.DiscreteValuationRing.NormalDomainHeightOneIntersection
public import MMP.RingTheory.DiscreteValuationRing.HeightOneLocalization
public import MMP.AlgebraicGeometry.Toroidal.LogSmooth.StrictSmoothPullback
public import MMP.AlgebraicGeometry.Normalization.NormalConnectedComponents

/-!
# Logarithmic derivations divide chart monomials

Let `(V, u, Q, θ, m, φ, ψ)` be a toroidal chart (`ToroidalChartOverBase`) of `(W, D_W, f)`, with
étale maps `φ : U ⟶ W` and `ψ : U ⟶ M = V ×_{𝔸^r} 𝔸_Q × 𝔸^m`. For `q ∈ Q` write `χ^q` also for its
pullback to `U` along `ψ` and the projection `M → 𝔸_Q`. Let `U₀ ⊆ U` be open and `δ` a derivation
of `𝒪_{U₀}` which maps the ideal `𝒥` of `φ⁻¹(D_W) ∩ U₀` into itself. Then `δ(χ^q) ∈ χ^q · 𝒪(U₀)`
for every `q ∈ Q`.

The proof is local on `U₀`. The scheme `U` is normal and `U ∖ φ⁻¹(D_W)` is dense; on it `χ^q` is a
unit, since `ψ` maps it into `V ×_{𝔸^r} T_Q × 𝔸^m`. So at a point `y ∈ U₀` the local ring
`R = 𝒪_{U,y}` is a noetherian normal domain, `χ^q ≠ 0` in `R`, and `𝒥_y` is a nonzero radical
ideal. At a height one prime `𝔭` of `R` the ring `R_𝔭` is a discrete valuation ring; either `χ^q`
is a unit in `R_𝔭`, or `𝒥_y R_𝔭 = (π)` for a uniformizer `π`, so `δ(π) ∈ (π)` and, writing
`χ^q = ε π^a`, `δ(χ^q) / χ^q = δ(ε) / ε + a δ(π) / π ∈ R_𝔭`. By Hartogs, `δ(χ^q) / χ^q ∈ R`.

## Main results

* `ToroidalChartOverBase.monomial_dvd_derivation_monomial`: the pulled-back monomial `χ^q` divides
  `δ(χ^q)` in `Γ(U₀, 𝒪)`.

## Implementation notes

* A derivation of `𝒪_{U₀}` is `(PresheafOfModulesOfCommRing.unit U₀.presheaf).Derivation g.c` for a
  morphism `g : U₀ ⟶ S`, as in `Etale.existsUnique_derivation_extension`. Derivations over `ℂ` are
  the case `S = Spec ℂ`; the argument only uses the Leibniz rule, so `S` is arbitrary, and the
  relative logarithmic derivations (`S = B`) are covered as well.
* The ideal of `φ⁻¹(D_W) ∩ U₀` is the scheme-theoretic preimage `D_W.comap (U₀.ι ≫ φ)`, and
  "`δ` preserves it" is stated on the ideals of sections over affine opens of `U₀`.
* The monomial `χ^q` on `U₀` is the pullback of the global section `χ^q` of `Spec k[Q]` along
  `U₀ ⟶ U ⟶ M ⟶ 𝔸_Q`, and `δ(χ^q) ∈ χ^q 𝒪(U₀)` is divisibility in the ring `Γ(U₀, 𝒪)`.
* The statement is made for any toroidal chart; that `(W, D_W, f)` is log smooth is not assumed.
  The chart alone makes `U` log smooth: it is étale over the model `M`, which is log smooth, with
  boundary `ψ⁻¹(∂M) = φ⁻¹(D_W)`.

## References

* [D. Abramovich, M. Temkin, J. Włodarczyk, *Relative desingularization and principalization of
  ideals*, arXiv:2003.03659]
-/

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry Opposite

universe u

namespace MMP

section DerivationAlgebra

private lemma d_pow_succ {A : Type*} [CommRing A] (d : A →+ A)
    (hd : ∀ x y, d (x * y) = x * d y + y * d x) (x : A) (n : ℕ) :
    d (x ^ (n + 1)) = ((n + 1 : ℕ) : A) * x ^ n * d x := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [pow_succ', hd, ih]
    push_cast
    ring

/-- A radical nonzero ideal contained in a height-one prime `𝔭` of a noetherian normal domain
contains an element generating the maximal ideal of the discrete valuation ring `A_𝔭`. -/
private lemma exists_mem_span_maximalIdeal {A : Type*} [CommRing A] [IsDomain A]
    [IsNoetherianRing A] [IsIntegrallyClosed A] (J : Ideal A) (hJ : J.IsRadical) (hJ0 : J ≠ ⊥)
    (𝔭 : Ideal A) [𝔭.IsPrime] (h𝔭 : 𝔭.height = 1) (hle : J ≤ 𝔭) :
    ∃ j ∈ J, IsLocalRing.maximalIdeal (Localization.AtPrime 𝔭) =
      Ideal.span {algebraMap A (Localization.AtPrime 𝔭) j} := by
  haveI : IsDiscreteValuationRing (Localization.AtPrime 𝔭) :=
    MMP.IsLocalization.AtPrime.isDiscreteValuationRing_of_height_eq_one 𝔭 h𝔭 _
  obtain ⟨j₀, hj₀, hj₀0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hJ0
  obtain ⟨π, hπ⟩ := IsDiscreteValuationRing.exists_irreducible (Localization.AtPrime 𝔭)
  have hinj : Function.Injective (algebraMap A (Localization.AtPrime 𝔭)) :=
    IsLocalization.injective _ 𝔭.primeCompl_le_nonZeroDivisors
  obtain ⟨n, u, hu⟩ := IsDiscreteValuationRing.eq_unit_mul_pow_irreducible
    ((map_ne_zero_iff _ hinj).2 hj₀0) hπ
  have hn : n ≠ 0 := by
    rintro rfl
    have hm : algebraMap A (Localization.AtPrime 𝔭) j₀ ∈
        IsLocalRing.maximalIdeal (Localization.AtPrime 𝔭) :=
      (IsLocalization.AtPrime.to_map_mem_maximal_iff _ 𝔭 _).2 (hle hj₀)
    rw [hu, pow_zero, mul_one] at hm
    exact (IsLocalRing.mem_maximalIdeal _).1 hm u.isUnit
  obtain ⟨k, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hn
  obtain ⟨⟨x, s⟩, hxs⟩ := IsLocalization.surj 𝔭.primeCompl π
  obtain ⟨⟨e, t⟩, het⟩ := IsLocalization.surj 𝔭.primeCompl
    ((u⁻¹ : (Localization.AtPrime 𝔭)ˣ) : Localization.AtPrime 𝔭)
  simp only at hxs het
  have h1 : algebraMap A (Localization.AtPrime 𝔭) (x ^ (k + 1) * t) =
      algebraMap A (Localization.AtPrime 𝔭) (e * j₀ * s ^ (k + 1)) := by
    have hπn : π ^ (k + 1) = ((u⁻¹ : (Localization.AtPrime 𝔭)ˣ) : Localization.AtPrime 𝔭) *
        algebraMap A (Localization.AtPrime 𝔭) j₀ := by
      rw [hu, ← mul_assoc, Units.inv_mul, one_mul]
    simp only [map_mul, map_pow, ← hxs, ← het]
    rw [mul_pow, hπn]
    ring
  have h2 := hinj h1
  have hxt : (x * t) ^ (k + 1) ∈ J := by
    have : (x * t) ^ (k + 1) = (t : A) ^ k * (x ^ (k + 1) * t) := by ring
    rw [this, h2]
    exact J.mul_mem_left _ (J.mul_mem_right _ (J.mul_mem_left _ hj₀))
  have hxt' : x * t ∈ J := hJ ⟨k + 1, hxt⟩
  refine ⟨x * t, hxt', ?_⟩
  have hπ' := (IsDiscreteValuationRing.irreducible_iff_uniformizer π).1 hπ
  have hunit : IsUnit (algebraMap A (Localization.AtPrime 𝔭) ((s : A) * t)) :=
    IsLocalization.map_units _ (s * t)
  have : algebraMap A (Localization.AtPrime 𝔭) (x * t) =
      π * algebraMap A (Localization.AtPrime 𝔭) ((s : A) * t) := by
    rw [map_mul, map_mul, ← hxs]; ring
  rw [this, Ideal.span_singleton_mul_right_unit hunit, hπ']

/-- At a height-one prime `𝔭`, `d a / a` lies in the localization `A_𝔭`. -/
private lemma exists_mul_derivation_eq {A : Type*} [CommRing A] [IsDomain A]
    [IsNoetherianRing A] [IsIntegrallyClosed A] (d : A →+ A)
    (hd : ∀ x y, d (x * y) = x * d y + y * d x) (J : Ideal A) (hJ : J.IsRadical) (hJ0 : J ≠ ⊥)
    (hdJ : ∀ x ∈ J, d x ∈ J) (a : A) (ha : a ≠ 0) (𝔭 : Ideal A) [𝔭.IsPrime]
    (h𝔭 : 𝔭.height = 1) (hax : a ∈ 𝔭 → J ≤ 𝔭) : ∃ s y : A, s ∉ 𝔭 ∧ s * d a = y * a := by
  by_cases ha𝔭 : a ∈ 𝔭
  · obtain ⟨j, hjJ, hjmax⟩ := exists_mem_span_maximalIdeal J hJ hJ0 𝔭 h𝔭 (hax ha𝔭)
    haveI : IsDiscreteValuationRing (Localization.AtPrime 𝔭) :=
      MMP.IsLocalization.AtPrime.isDiscreteValuationRing_of_height_eq_one 𝔭 h𝔭 _
    have hinj : Function.Injective (algebraMap A (Localization.AtPrime 𝔭)) :=
      IsLocalization.injective _ 𝔭.primeCompl_le_nonZeroDivisors
    have hϖ : Irreducible (algebraMap A (Localization.AtPrime 𝔭) j) :=
      (IsDiscreteValuationRing.irreducible_iff_uniformizer _).2 hjmax
    obtain ⟨n, u, hu⟩ := IsDiscreteValuationRing.eq_unit_mul_pow_irreducible
      ((map_ne_zero_iff _ hinj).2 ha) hϖ
    obtain ⟨⟨e, s⟩, hes⟩ := IsLocalization.surj 𝔭.primeCompl (u : Localization.AtPrime 𝔭)
    simp only at hes
    have heA : e ∉ 𝔭 := by
      have : IsUnit (algebraMap A (Localization.AtPrime 𝔭) e) := by
        rw [← hes]; exact u.isUnit.mul (IsLocalization.map_units _ s)
      exact (IsLocalization.AtPrime.isUnit_to_map_iff (Localization.AtPrime 𝔭) 𝔭 e).1 this
    have h1 : a * s = e * j ^ n := by
      apply hinj
      simp only [map_mul, map_pow]
      rw [← hes, hu]; ring
    have hdj : algebraMap A (Localization.AtPrime 𝔭) (d j) ∈
        Ideal.span {algebraMap A (Localization.AtPrime 𝔭) j} := by
      rw [← hjmax]
      exact (IsLocalization.AtPrime.to_map_mem_maximal_iff _ 𝔭 _).2 (hax ha𝔭 (hdJ j hjJ))
    obtain ⟨w, hw⟩ := Ideal.mem_span_singleton'.1 hdj
    obtain ⟨⟨y', s'⟩, hws⟩ := IsLocalization.surj 𝔭.primeCompl w
    simp only at hws
    have h3 : (s' : A) * d j = y' * j := by
      apply hinj
      simp only [map_mul]
      rw [← hws, ← hw]; ring
    rcases n with _ | m
    · exfalso
      rw [pow_zero, mul_one] at h1
      exact heA (h1 ▸ 𝔭.mul_mem_right _ ha𝔭)
    · have h1' := congrArg d h1
      rw [hd, hd, d_pow_succ d hd] at h1'
      refine ⟨e * s' * s, -e * s' * d s + s' * s * d e + ((m + 1 : ℕ) : A) * e * y' * s, ?_, ?_⟩
      · exact 𝔭.primeCompl.mul_mem (𝔭.primeCompl.mul_mem heA s'.2) s.2
      · linear_combination (e * s') * h1' - s' * d e * h1 + (((m + 1 : ℕ) : A) * e ^ 2 * j ^ m) * h3
          - (((m + 1 : ℕ) : A) * e * y') * h1
  · exact ⟨a, d a, ha𝔭, mul_comm _ _⟩

/-- **Hartogs argument for a derivation.** Let `A` be a noetherian normal domain, `d` a derivation
of `A`, `J` a nonzero radical ideal preserved by `d` and `a ≠ 0` an element all of whose height-one
primes contain `J`. Then `a` divides `d a`. -/
private lemma dvd_derivation_of_forall_height_one {A : Type*} [CommRing A] [IsDomain A]
    [IsNoetherianRing A] [IsIntegrallyClosed A] (d : A →+ A)
    (hd : ∀ x y, d (x * y) = x * d y + y * d x) (J : Ideal A) (hJ : J.IsRadical) (hJ0 : J ≠ ⊥)
    (hdJ : ∀ x ∈ J, d x ∈ J) (a : A) (ha : a ≠ 0)
    (hax : ∀ 𝔭 : Ideal A, 𝔭.IsPrime → 𝔭.height = 1 → a ∈ 𝔭 → J ≤ 𝔭) : a ∣ d a := by
  have hK : ∀ x : A, x ≠ 0 → algebraMap A (FractionRing A) x ≠ 0 := fun x hx =>
    (map_ne_zero_iff _ (IsFractionRing.injective A (FractionRing A))).2 hx
  have hz : algebraMap A (FractionRing A) (d a) * (algebraMap A (FractionRing A) a)⁻¹ ∈
      (⨅ 𝔭 : PrimeSpectrum A, ⨅ _ : 𝔭.asIdeal.height = 1,
      Localization.subalgebra.ofField (FractionRing A) _
        𝔭.asIdeal.primeCompl_le_nonZeroDivisors) := by
    refine Algebra.mem_iInf.mpr fun 𝔭 => Algebra.mem_iInf.mpr fun h𝔭 => ?_
    haveI := 𝔭.isPrime
    obtain ⟨s, y, hs, hsy⟩ := exists_mul_derivation_eq d hd J hJ hJ0 hdJ a ha 𝔭.asIdeal h𝔭
      (hax _ 𝔭.isPrime h𝔭)
    have hs0 : s ≠ 0 := fun h => hs (h ▸ 𝔭.asIdeal.zero_mem)
    refine ⟨y, s, hs, ?_⟩
    have := congrArg (algebraMap A (FractionRing A)) hsy
    simp only [map_mul] at this
    rw [← div_eq_mul_inv, ← div_eq_mul_inv, div_eq_div_iff (hK a ha) (hK s hs0)]
    linear_combination this
  rw [MMP.iInf_localization_height_eq_one_eq_bot (FractionRing A), Algebra.mem_bot] at hz
  obtain ⟨b, hb⟩ := hz
  refine ⟨b, ?_⟩
  apply IsFractionRing.injective A (FractionRing A)
  rw [map_mul, hb, mul_left_comm, mul_inv_cancel₀ (hK a ha), mul_one]

end DerivationAlgebra

section LocalToGlobal

open TopologicalSpace

private lemma mem_primeIdealOf_iff {X : Scheme.{u}} {V : X.Opens} (hV : IsAffineOpen V) (x : V)
    (s : Γ(X, V)) : s ∈ (hV.primeIdealOf x).asIdeal ↔
      X.presheaf.germ V x x.2 s ∈ IsLocalRing.maximalIdeal (X.presheaf.stalk x) := by
  letI := TopCat.Presheaf.algebra_section_stalk X.presheaf x
  haveI := hV.isLocalization_stalk x
  exact (IsLocalization.AtPrime.to_map_mem_maximal_iff (X.presheaf.stalk x) _ s).symm

private lemma germ_injective_of_isDomain {X : Scheme.{u}} {V : X.Opens} (hV : IsAffineOpen V)
    [IsDomain Γ(X, V)] (x : V) : Function.Injective (X.presheaf.germ V x x.2) := by
  letI := TopCat.Presheaf.algebra_section_stalk X.presheaf x
  haveI := hV.isLocalization_stalk x
  exact IsLocalization.injective (X.presheaf.stalk x)
    (hV.primeIdealOf x).asIdeal.primeCompl_le_nonZeroDivisors

private lemma fromSpec_mem {X : Scheme.{u}} {V : X.Opens} (hV : IsAffineOpen V)
    (p : PrimeSpectrum Γ(X, V)) : hV.fromSpec p ∈ V := by
  have : hV.fromSpec p ∈ Set.range hV.fromSpec := ⟨p, rfl⟩
  rwa [hV.range_fromSpec] at this

private lemma primeIdealOf_fromSpec {X : Scheme.{u}} {V : X.Opens} (hV : IsAffineOpen V)
    (p : PrimeSpectrum Γ(X, V)) : hV.primeIdealOf ⟨hV.fromSpec p, fromSpec_mem hV p⟩ = p :=
  hV.fromSpec.isOpenEmbedding.injective (hV.fromSpec_primeIdealOf _)

private lemma vanishingIdeal_ideal_ne_bot {X : Scheme.{u}} (T : Closeds X) {V : X.Opens}
    (hV : IsAffineOpen V) (y : V) (hyT : (y : X) ∉ T) :
    (Scheme.IdealSheafData.vanishingIdeal T).ideal ⟨V, hV⟩ ≠ ⊥ := by
  intro h0
  have hJeq : (Scheme.IdealSheafData.vanishingIdeal T).ideal ⟨V, hV⟩ =
      PrimeSpectrum.vanishingIdeal (hV.fromSpec ⁻¹' (T : Set X) :
        Set (PrimeSpectrum Γ(X, V))) :=
    Scheme.IdealSheafData.vanishingIdeal_ideal T ⟨V, hV⟩
  have hyJ : hV.fromSpec (hV.primeIdealOf y) = y := hV.fromSpec_primeIdealOf y
  have hcl : IsClosed (hV.fromSpec ⁻¹' (T : Set X) : Set (PrimeSpectrum Γ(X, V))) :=
    T.isClosed.preimage hV.fromSpec.continuous
  have hmem : hV.primeIdealOf y ∈ PrimeSpectrum.zeroLocus
      (PrimeSpectrum.vanishingIdeal (hV.fromSpec ⁻¹' (T : Set X) :
        Set (PrimeSpectrum Γ(X, V))) : Set Γ(X, V)) := by
    rw [← hJeq, h0]
    intro s hs
    rw [SetLike.mem_coe, Ideal.mem_bot] at hs
    rw [hs]
    exact Submodule.zero_mem _
  rw [PrimeSpectrum.zeroLocus_vanishingIdeal_eq_closure, hcl.closure_eq] at hmem
  exact hyT (hyJ ▸ hmem)

/-- On an affine open `V` with `Γ(X, V)` a noetherian normal domain, let `δ` preserve the ideal of
the closed set `T`, let `a` be a global section that is a unit at every point off `T`, and let
`y ∈ V` lie off `T`. Then `δ (a|_V) = a|_V * b` for some `b : Γ(X, V)`. -/
private lemma exists_eq_mul_of_isAffineOpen {X : Scheme.{u}} {S : Scheme.{u}} {g : X ⟶ S}
    (δ : (PresheafOfModulesOfCommRing.unit X.presheaf).Derivation g.c)
    (T : Closeds X) (a : Γ(X, ⊤))
    (hu : ∀ x : X, x ∉ T → IsUnit (X.presheaf.germ ⊤ x trivial a))
    {V : X.Opens} (hV : IsAffineOpen V) (y : V) (hyT : (y : X) ∉ T)
    [IsDomain Γ(X, V)] [IsNoetherianRing Γ(X, V)] [IsIntegrallyClosed Γ(X, V)]
    (hδ : ∀ s ∈ (Scheme.IdealSheafData.vanishingIdeal T).ideal ⟨V, hV⟩,
      δ.d (X := op V) s ∈ (Scheme.IdealSheafData.vanishingIdeal T).ideal ⟨V, hV⟩) :
    ∃ b : Γ(X, V), δ.d (X := op V) (X.presheaf.map (homOfLE (le_top : V ≤ ⊤)).op a) =
      X.presheaf.map (homOfLE (le_top : V ≤ ⊤)).op a * b := by
  obtain ⟨D, hD⟩ : ∃ D : Γ(X, V) →+ Γ(X, V), ∀ x, D x = δ.d (X := op V) x :=
    ⟨δ.d, fun _ => rfl⟩
  set ar : Γ(X, V) := X.presheaf.map (homOfLE (le_top : V ≤ ⊤)).op a with har
  have hgerm : ∀ x : V, (x : X) ∉ T → IsUnit (X.presheaf.germ V x x.2 ar) := by
    intro x hx
    have := X.presheaf.germ_res_apply (homOfLE (le_top : V ≤ ⊤)) x x.2 a
    rw [har]
    erw [this]
    exact hu x hx
  have hmul : ∀ x z : Γ(X, V), D (x * z) = x * D z + z * D x := fun x z => by
    rw [hD, hD, hD]; exact δ.d_mul (X := op V) x z
  set J := (Scheme.IdealSheafData.vanishingIdeal T).ideal ⟨V, hV⟩ with hJdef
  have hJeq : J = PrimeSpectrum.vanishingIdeal (hV.fromSpec ⁻¹' (T : Set X) :
      Set (PrimeSpectrum Γ(X, V))) :=
    Scheme.IdealSheafData.vanishingIdeal_ideal T ⟨V, hV⟩
  have hrad : J.IsRadical := hJeq ▸ PrimeSpectrum.isRadical_vanishingIdeal _
  have hJ0 : J ≠ ⊥ := vanishingIdeal_ideal_ne_bot T hV y hyT
  have har0 : ar ≠ 0 := by
    intro h0
    have := hgerm y hyT
    rw [h0, map_zero] at this
    exact not_isUnit_zero this
  have hax : ∀ 𝔭 : Ideal Γ(X, V), 𝔭.IsPrime → 𝔭.height = 1 → ar ∈ 𝔭 → J ≤ 𝔭 := by
    intro 𝔭 h𝔭 _ har𝔭
    refine Classical.byContradiction fun hJ𝔭 => ?_
    let p : PrimeSpectrum Γ(X, V) := ⟨𝔭, h𝔭⟩
    have hxV : hV.fromSpec p ∈ V := fromSpec_mem hV p
    have hxT : hV.fromSpec p ∉ T := fun hxT => hJ𝔭 fun s hs => by
      rw [hJeq, PrimeSpectrum.mem_vanishingIdeal] at hs
      exact hs p hxT
    have hp : hV.primeIdealOf ⟨hV.fromSpec p, hxV⟩ = p := primeIdealOf_fromSpec hV p
    have : ar ∈ (hV.primeIdealOf ⟨hV.fromSpec p, hxV⟩).asIdeal := by rw [hp]; exact har𝔭
    rw [mem_primeIdealOf_iff] at this
    exact (IsLocalRing.mem_maximalIdeal _).1 this (hgerm ⟨hV.fromSpec p, hxV⟩ hxT)
  obtain ⟨b, hb⟩ := dvd_derivation_of_forall_height_one D hmul J hrad hJ0
    (fun s hs => by rw [hD]; exact hδ s hs) ar har0 hax
  exact ⟨b, by rw [← hD]; exact hb⟩

/-- Every point of a normal locally noetherian scheme has an affine open neighbourhood whose ring
of sections is a normal domain. -/
private lemma exists_isAffineOpen_isDomain {X : Scheme.{u}} [IsNormal X] [IsLocallyNoetherian X]
    (x : X) : ∃ (V : X.Opens) (_ : IsAffineOpen V), x ∈ V ∧ IsDomain Γ(X, V) ∧
      IsIntegrallyClosed Γ(X, V) := by
  obtain ⟨⟨U, hU, hUi, -⟩, -⟩ := exists_opens_connectedComponents_isIntegral_of_isNormal (X := X)
  set c := ConnectedComponents.mk x with hc
  have hxU : x ∈ (U c : Set X) := by rw [hU]; rfl
  haveI : IsIntegral (U c) := (hUi c).1
  have hN : IsNormal (U c) := (hUi c).2
  let x' : (U c).toScheme := ⟨x, hxU⟩
  obtain ⟨W, hW, hxW, -⟩ := exists_isAffineOpen_mem_and_subset
    (X := (U c).toScheme) (x := x') (U := ⊤) trivial
  haveI : Nonempty W := ⟨⟨x', hxW⟩⟩
  have hdom : IsDomain Γ((U c).toScheme, W) := IsIntegral.component_integral W
  have hint : IsIntegrallyClosed Γ((U c).toScheme, W) :=
    (isNormal_iff_forall_affineOpen_normal (U c).toScheme).mp hN ⟨W, hW⟩ inferInstance
  let e : Γ(X, (U c).ι ''ᵁ W) ≃+* Γ((U c).toScheme, W) :=
    ((U c).ι.appIso W).commRingCatIsoToRingEquiv
  refine ⟨(U c).ι ''ᵁ W, hW.image_of_isOpenImmersion _, ⟨x', hxW, rfl⟩, ?_, ?_⟩
  · exact e.toMulEquiv.isDomain Γ((U c).toScheme, W)
  · exact IsIntegrallyClosed.of_equiv e.symm

private lemma germ_res_top {X : Scheme.{u}} (W : X.Opens) (z : X) (hz : z ∈ W) (a : Γ(X, ⊤)) :
    X.presheaf.germ W z hz (X.presheaf.map (homOfLE (le_top : W ≤ ⊤)).op a) =
      X.presheaf.germ ⊤ z trivial a := by
  have := X.presheaf.germ_res_apply (homOfLE (le_top : W ≤ ⊤)) z hz a
  erw [this]

private lemma res_res {X : Scheme.{u}} {U V W : X.Opens} (hUV : U ≤ V) (hVW : V ≤ W)
    (s : Γ(X, W)) : X.presheaf.map (homOfLE hUV).op (X.presheaf.map (homOfLE hVW).op s) =
      X.presheaf.map (homOfLE (hUV.trans hVW)).op s := by
  rw [← ConcreteCategory.comp_apply, ← X.presheaf.map_comp]
  rfl

private lemma eq_of_mul_res_eq {X : Scheme.{u}} [IsNormal X] (a : Γ(X, ⊤))
    (hgerm : ∀ z : X, X.presheaf.germ ⊤ z trivial a ≠ 0) (W : X.Opens) (s s' : Γ(X, W))
    (h : X.presheaf.map (homOfLE (le_top : W ≤ ⊤)).op a * s =
      X.presheaf.map (homOfLE (le_top : W ≤ ⊤)).op a * s') : s = s' := by
  refine TopCat.Presheaf.section_ext X.sheaf W s s' fun z hz => ?_
  show X.presheaf.germ W z hz s = X.presheaf.germ W z hz s'
  have h' := congrArg (X.presheaf.germ W z hz) h
  rw [map_mul, map_mul, germ_res_top W z hz a] at h'
  have hD : IsDomain (X.presheaf.stalk z) := IsNormal.stalk_isDomain z
  exact mul_left_cancel₀ (hgerm z) h'

private lemma d_res_eq_mul_of_le {X : Scheme.{u}} {S : Scheme.{u}} {g : X ⟶ S}
    (δ : (PresheafOfModulesOfCommRing.unit X.presheaf).Derivation g.c) (a : Γ(X, ⊤))
    {V W : X.Opens} (hW : W ≤ V) (b : Γ(X, V))
    (hb : δ.d (X := op V) (X.presheaf.map (homOfLE (le_top : V ≤ ⊤)).op a) =
      X.presheaf.map (homOfLE (le_top : V ≤ ⊤)).op a * b) :
    δ.d (X := op W) (X.presheaf.map (homOfLE (le_top : W ≤ ⊤)).op a) =
      X.presheaf.map (homOfLE (le_top : W ≤ ⊤)).op a * X.presheaf.map (homOfLE hW).op b := by
  have e1 : X.presheaf.map (homOfLE (le_top : W ≤ ⊤)).op a =
      X.presheaf.map (homOfLE hW).op (X.presheaf.map (homOfLE (le_top : V ≤ ⊤)).op a) := by
    rw [res_res]
  have hdm : δ.d (X := op W) (X.presheaf.map (homOfLE hW).op
      (X.presheaf.map (homOfLE (le_top : V ≤ ⊤)).op a)) =
      X.presheaf.map (homOfLE hW).op (δ.d (X := op V)
        (X.presheaf.map (homOfLE (le_top : V ≤ ⊤)).op a)) :=
    δ.d_map (homOfLE hW).op _
  rw [e1, hdm, hb, map_mul]

/-- **Local-to-global step.** Let `X` be a normal locally noetherian scheme, `T ⊆ X` a closed
nowhere dense set, `a` a global section which is a unit at every point off `T`, and `δ` a
derivation of `𝒪_X` preserving the ideal of `T`. Then `a ∣ δ a`. -/
private theorem dvd_derivation_of_isNormal {X : Scheme.{u}} [IsNormal X] [IsLocallyNoetherian X]
    {S : Scheme.{u}} {g : X ⟶ S}
    (δ : (PresheafOfModulesOfCommRing.unit X.presheaf).Derivation g.c)
    (T : Closeds X) (hT : Dense (T : Set X)ᶜ) (a : Γ(X, ⊤))
    (hu : ∀ x : X, x ∉ T → IsUnit (X.presheaf.germ ⊤ x trivial a))
    (hδ : ∀ V : X.affineOpens, ∀ s ∈ (Scheme.IdealSheafData.vanishingIdeal T).ideal V,
      δ.d (X := op V.1) s ∈ (Scheme.IdealSheafData.vanishingIdeal T).ideal V) :
    a ∣ δ.d (X := op ⊤) a := by
  choose V hV hxV hdom hint using exists_isAffineOpen_isDomain (X := X)
  have hy : ∀ x, ∃ y : V x, (y : X) ∉ T := by
    intro x
    obtain ⟨y, hyV, hyT⟩ := hT.inter_open_nonempty (V x : Set X) (V x).isOpen ⟨x, hxV x⟩
    exact ⟨⟨y, hyV⟩, hyT⟩
  choose y hyT using hy
  have hnoeth : ∀ x, IsNoetherianRing Γ(X, V x) := fun x =>
    IsLocallyNoetherian.component_noetherian ⟨V x, hV x⟩
  have hb : ∀ x, ∃ b : Γ(X, V x), δ.d (X := op (V x))
      (X.presheaf.map (homOfLE (le_top : V x ≤ ⊤)).op a) =
      X.presheaf.map (homOfLE (le_top : V x ≤ ⊤)).op a * b := by
    intro x
    haveI := hdom x
    haveI := hint x
    haveI := hnoeth x
    exact exists_eq_mul_of_isAffineOpen δ T a hu (hV x) (y x) (hyT x) (hδ ⟨V x, hV x⟩)
  choose b hb using hb
  have hgerm : ∀ z : X, X.presheaf.germ ⊤ z trivial a ≠ 0 := by
    intro z h0
    haveI := hdom z
    have h1 : X.presheaf.germ (V z) z (hxV z) (X.presheaf.map (homOfLE (le_top : V z ≤ ⊤)).op a)
        = 0 := by rw [germ_res_top]; exact h0
    have h2 : X.presheaf.map (homOfLE (le_top : V z ≤ ⊤)).op a = 0 :=
      germ_injective_of_isDomain (hV z) ⟨z, hxV z⟩ (h1.trans (map_zero _).symm)
    have h3 := germ_res_top (V z) (y z) (y z).2 a
    rw [h2, map_zero] at h3
    exact (hu _ (hyT z)).ne_zero h3.symm
  have hnzd := eq_of_mul_res_eq a hgerm
  have hcompat : TopCat.Presheaf.IsCompatible X.sheaf.obj V b := by
    intro i j
    apply hnzd
    have h1 := d_res_eq_mul_of_le δ a (inf_le_left : V i ⊓ V j ≤ V i) (b i) (hb i)
    have h2 := d_res_eq_mul_of_le δ a (inf_le_right : V i ⊓ V j ≤ V j) (b j) (hb j)
    exact h1.symm.trans h2
  obtain ⟨s, hs⟩ : ∃ s : Γ(X, ⊤), ∀ i, X.presheaf.map (homOfLE (le_top : V i ≤ ⊤)).op s = b i := by
    obtain ⟨s, hs, -⟩ := TopCat.Sheaf.existsUnique_gluing' X.sheaf V ⊤ (fun i => homOfLE le_top)
      (fun z _ => Opens.mem_iSup.2 ⟨z, hxV z⟩) b hcompat
    exact ⟨s, hs⟩
  refine ⟨s, ?_⟩
  refine TopCat.Sheaf.eq_of_locally_eq' X.sheaf V ⊤ (fun i => homOfLE le_top)
    (fun z _ => Opens.mem_iSup.2 ⟨z, hxV z⟩) _ _ fun i => ?_
  have hdm : δ.d (X := op (V i)) (X.presheaf.map (homOfLE (le_top : V i ≤ ⊤)).op a) =
      X.presheaf.map (homOfLE (le_top : V i ≤ ⊤)).op (δ.d (X := op ⊤) a) :=
    δ.d_map (homOfLE (le_top : V i ≤ ⊤)).op a
  have hs' : X.presheaf.map (homOfLE (le_top : V i ≤ ⊤)).op s = b i := hs i
  change X.presheaf.map (homOfLE (le_top : V i ≤ ⊤)).op (δ.d (X := op ⊤) a) =
    X.presheaf.map (homOfLE (le_top : V i ≤ ⊤)).op (a * s)
  rw [← hdm, hb i, map_mul, hs']

end LocalToGlobal

section Toric

open TopologicalSpace

private lemma exists_add_eq_nsmul_sum' {Q ι : Type*} [AddCommMonoid Q] [Fintype ι] (g : ι → Q)
    (hg : AddSubmonoid.closure (Set.range g) = ⊤) (c : Q) :
    ∃ (n : ℕ) (c' : Q), c + c' = n • ∑ i, g i := by
  classical
  have hc : c ∈ AddSubmonoid.closure (Set.range g) := by rw [hg]; trivial
  induction hc using AddSubmonoid.closure_induction with
  | mem x hx =>
    obtain ⟨i, rfl⟩ := hx
    exact ⟨1, ∑ j ∈ Finset.univ.erase i, g j, by
      rw [one_nsmul, Finset.add_sum_erase _ _ (Finset.mem_univ i)]⟩
  | zero => exact ⟨0, 0, by simp⟩
  | add x y _ _ hx hy =>
    obtain ⟨n, a, ha⟩ := hx
    obtain ⟨m, b, hb⟩ := hy
    exact ⟨n + m, a + b, by rw [add_nsmul, ← ha, ← hb]; abel⟩

/-- A monomial is a unit at every point off the toric boundary. -/
private lemma isUnit_germ_monomial {k : Type u} [Field k] {Q : Type u} [AddCommMonoid Q]
    [IsToricAddMonoid Q] (q : Q) (y : Spec (.of (AddMonoidAlgebra k Q)))
    (hy : y ∉ (monoidToricBoundary k Q).support) :
    IsUnit ((Spec (.of (AddMonoidAlgebra k Q))).presheaf.germ ⊤ y trivial
      ((Scheme.ΓSpecIso (.of (AddMonoidAlgebra k Q))).inv (AddMonoidAlgebra.of' k Q q))) := by
  classical
  rw [← Scheme.mem_basicOpen_top, basicOpen_eq_of_affine]
  obtain ⟨s, hs⟩ := AddMonoid.exists_of_isAddFG Q
  have hg : AddSubmonoid.closure (Set.range (Subtype.val : s → Q)) = ⊤ := by
    rw [Subtype.range_coe]; exact hs
  obtain ⟨-, hrange⟩ := isOpenImmersion_and_range_eq_basicOpen_of_closure_range_eq_top k
    (Subtype.val : s → Q) hg
  set q₀ : Q := ∑ i : s, (i : Q) with hq₀
  set T := Set.range (Spec.map (CommRingCat.ofHom (AddMonoidAlgebra.mapDomainRingHom k
    (Algebra.GrothendieckAddGroup.of (M := Q))))).base with hT
  have hsupp : ((monoidToricBoundary k Q).support : Set (Spec (.of (AddMonoidAlgebra k Q)))) =
      closure Tᶜ := by
    unfold monoidToricBoundary
    rw [Scheme.IdealSheafData.coe_support_vanishingIdeal]
    rfl
  have hyT : y ∈ T := by
    by_contra h
    exact hy (by
      show y ∈ ((monoidToricBoundary k Q).support : Set _)
      rw [hsupp]; exact subset_closure h)
  rw [hrange] at hyT
  have hy0 : AddMonoidAlgebra.of' k Q q₀ ∉ y.asIdeal := hyT
  obtain ⟨n, c', hc'⟩ := exists_add_eq_nsmul_sum' (Subtype.val : s → Q) hg q
  change AddMonoidAlgebra.of' k Q q ∉ y.asIdeal
  intro hq
  apply hy0
  have h1 : AddMonoidAlgebra.of' k Q q₀ ^ n =
      AddMonoidAlgebra.of' k Q q * AddMonoidAlgebra.of' k Q c' := by
    rw [AddMonoidAlgebra.of'_apply, AddMonoidAlgebra.of'_apply, AddMonoidAlgebra.of'_apply,
      AddMonoidAlgebra.single_pow, AddMonoidAlgebra.single_mul_single, hc']
    simp only [one_pow, one_mul, hq₀]
  have h2 : AddMonoidAlgebra.of' k Q q₀ ^ n ∈ y.asIdeal := by
    rw [h1]; exact y.asIdeal.mul_mem_right _ hq
  exact y.isPrime.mem_of_pow_mem n h2

/-- **The chart-independent core.** Let `π : X ⟶ 𝔸_Q` be smooth with `X` normal and the
complement of `π⁻¹(∂𝔸_Q)` dense. A derivation of `𝒪_X` preserving the ideal of `π⁻¹(∂𝔸_Q)`
maps the pulled-back monomial `χ^q` to a multiple of it. -/
private theorem dvd_derivation_pullback_monomial {k : Type u} [Field k] {Q : Type u}
    [AddCommMonoid Q] [IsToricAddMonoid Q] {X : Scheme.{u}}
    (π : X ⟶ Spec (.of (AddMonoidAlgebra k Q))) [Smooth π] [IsNormal X]
    (hdense : Dense (((monoidToricBoundary k Q).comap π).support : Set X)ᶜ)
    {S : Scheme.{u}} {g : X ⟶ S}
    (δ : (PresheafOfModulesOfCommRing.unit X.presheaf).Derivation g.c)
    (hδ : ∀ V : X.affineOpens, ∀ a ∈ ((monoidToricBoundary k Q).comap π).ideal V,
      δ.d (X := op V.1) a ∈ ((monoidToricBoundary k Q).comap π).ideal V) (q : Q) :
    π.appTop ((Scheme.ΓSpecIso (.of (AddMonoidAlgebra k Q))).inv (AddMonoidAlgebra.of' k Q q)) ∣
      δ.d (X := op ⊤) (π.appTop ((Scheme.ΓSpecIso (.of (AddMonoidAlgebra k Q))).inv
        (AddMonoidAlgebra.of' k Q q))) := by
  obtain ⟨-, hN, -⟩ := isDomain_isNoetherianRing_isIntegrallyClosed_addMonoidAlgebra k Q
  haveI : IsLocallyNoetherian (Spec (.of (AddMonoidAlgebra k Q))) := inferInstance
  haveI : IsLocallyNoetherian X := LocallyOfFiniteType.isLocallyNoetherian π
  let S0 : Closeds (Spec (.of (AddMonoidAlgebra k Q))) :=
    ⟨closure (Set.range (Spec.map (CommRingCat.ofHom (AddMonoidAlgebra.mapDomainRingHom k
      (Algebra.GrothendieckAddGroup.of (M := Q))))).base)ᶜ, isClosed_closure⟩
  have hbd : monoidToricBoundary k Q = Scheme.IdealSheafData.vanishingIdeal S0 := rfl
  let T : Closeds X := ⟨π.base ⁻¹' (S0 : Set _), S0.isClosed.preimage π.continuous⟩
  have hJ : (monoidToricBoundary k Q).comap π = Scheme.IdealSheafData.vanishingIdeal T := by
    rw [hbd]
    exact Helpers_lem_tsr_res2_chart_boundary_ideal.comap_vanishingIdeal_of_smooth π S0 T rfl
  rw [hJ] at hδ hdense
  have hT : Dense (T : Set X)ᶜ := by
    rwa [Scheme.IdealSheafData.coe_support_vanishingIdeal] at hdense
  refine dvd_derivation_of_isNormal δ T hT _ (fun x hx => ?_) hδ
  have hy : π x ∉ (monoidToricBoundary k Q).support := by
    intro h
    apply hx
    have : π x ∈ ((monoidToricBoundary k Q).support : Set _) := h
    rw [hbd, Scheme.IdealSheafData.coe_support_vanishingIdeal] at this
    exact this
  have hunit := isUnit_germ_monomial (k := k) q (π x) hy
  have h := ConcreteCategory.congr_hom (π.germ_stalkMap ⊤ x trivial) ((Scheme.ΓSpecIso
    (.of (AddMonoidAlgebra k Q))).inv (AddMonoidAlgebra.of' k Q q))
  rw [ConcreteCategory.comp_apply, ConcreteCategory.comp_apply] at h
  have hu2 := hunit.map (ConcreteCategory.hom (π.stalkMap x))
  rwa [h] at hu2

end Toric

/-- **Logarithmic derivations divide chart monomials.** Let `c` be a toroidal chart with étale maps
`φ : U ⟶ W` and `ψ : U ⟶ M`, let `U₀ ⊆ U` be open and `δ` a derivation of `𝒪_{U₀}` (relative to any
`g : U₀ ⟶ S`) mapping the ideal of `φ⁻¹(D_W) ∩ U₀` into itself. Then for every `q ∈ Q` the
monomial `χ^q`, pulled back to `U₀` along `ψ` and `M → 𝔸_Q`, divides `δ(χ^q)` in `Γ(U₀, 𝒪)`. -/
@[mmp "lem_tzn1_or_derivation_monomial_multiple"]
public theorem ToroidalChartOverBase.monomial_dvd_derivation_monomial {k : Type u} [Field k]
    {B W : Scheme.{u}} {sB : B ⟶ Spec (.of k)} {DB : Mori.Divisor B} {f : W ⟶ B}
    {DW : W.IdealSheafData} {w : W} (c : ToroidalChartOverBase sB DB f DW w) (U₀ : c.U.Opens)
    {S : Scheme.{u}} (g : U₀.toScheme ⟶ S)
    (δ : (PresheafOfModulesOfCommRing.unit U₀.toScheme.presheaf).Derivation g.c)
    (hδ : ∀ V : U₀.toScheme.affineOpens, ∀ a ∈ (DW.comap (U₀.ι ≫ c.φ)).ideal V,
      δ.d (X := op V.1) a ∈ (DW.comap (U₀.ι ≫ c.φ)).ideal V)
    (q : c.Q) :
    (U₀.ι ≫ c.ψ ≫ (𝔸(ULift.{u} (Fin c.m); _) ↘ _) ≫ pullback.snd
        (c.V.toScheme.toSpecΓ ≫ Spec.map (CommRingCat.ofHom
          (MvPolynomial.eval₂Hom ((Scheme.ΓSpecIso (.of k)).inv ≫ (c.V.ι ≫ sB).appTop).hom
            fun i : ULift.{u} (Fin c.r) ↦ c.V.topIso.inv (c.u i.down)) :
            CommRingCat.of (AddMonoidAlgebra k (ULift.{u} (Fin c.r) →₀ ℕ)) ⟶
              Γ(c.V.toScheme, ⊤)))
        (Spec.map (CommRingCat.ofHom (AddMonoidAlgebra.mapDomainRingHom k c.θ)))).appTop
        ((Scheme.ΓSpecIso (.of (AddMonoidAlgebra k c.Q))).inv (AddMonoidAlgebra.of' k c.Q q)) ∣
      δ.d (X := op ⊤)
        ((U₀.ι ≫ c.ψ ≫ (𝔸(ULift.{u} (Fin c.m); _) ↘ _) ≫ pullback.snd
          (c.V.toScheme.toSpecΓ ≫ Spec.map (CommRingCat.ofHom
            (MvPolynomial.eval₂Hom ((Scheme.ΓSpecIso (.of k)).inv ≫ (c.V.ι ≫ sB).appTop).hom
              fun i : ULift.{u} (Fin c.r) ↦ c.V.topIso.inv (c.u i.down)) :
              CommRingCat.of (AddMonoidAlgebra k (ULift.{u} (Fin c.r) →₀ ℕ)) ⟶
                Γ(c.V.toScheme, ⊤)))
          (Spec.map (CommRingCat.ofHom (AddMonoidAlgebra.mapDomainRingHom k c.θ)))).appTop
          ((Scheme.ΓSpecIso (.of (AddMonoidAlgebra k c.Q))).inv
            (AddMonoidAlgebra.of' k c.Q q))) := by
  haveI := c.etale_ψ
  haveI := c.isBaseChart.smooth
  haveI : Smooth (U₀.ι ≫ c.ψ) := inferInstance
  have hM := IsBaseChart.isLogSmoothOver_toroidalModel c.isBaseChart c.Q c.θ c.injective_gp
    c.not_isAddUnit c.m
  have hLS := hM.comp_of_smooth (U₀.ι ≫ c.ψ)
  haveI : IsNormal U₀.toScheme := hLS.isNormal
  have hd := hLS.dense_compl_support
  rw [Scheme.IdealSheafData.support_radical, ← Scheme.IdealSheafData.comap_comp] at hd
  rw [Scheme.IdealSheafData.comap_comp, c.comap_eq, ← Scheme.IdealSheafData.comap_comp,
    ← Scheme.IdealSheafData.comap_comp] at hδ
  simp only [Category.assoc] at hd hδ
  exact dvd_derivation_pullback_monomial _ hd δ hδ q

end MMP
