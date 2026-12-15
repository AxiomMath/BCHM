module
public import Mathlib
public import MMP.Attr
public import MMP.AlgebraicGeometry.Toroidal.CobordantBlowup.Branches.Defs
public import MMP.AlgebraicGeometry.Toroidal.CobordantBlowup.Branches.MonomialBranches
public import MMP.AlgebraicGeometry.Toroidal.CobordantBlowup.Branches.HenselizationMonomialNeZero
public import MMP.RingTheory.DiscreteValuationRing.HeightOneLocalization
public import MMP.RingTheory.DiscreteValuationRing.NormalDomainHeightOneIntersection

/-!
# Automorphisms fixing the branches fix the monomials up to units

Let `(V, u, Q, θ, m, φ : U ⟶ W, ψ)` be a toroidal chart of `(W, D_W, f)` over an algebraically
closed field `k` (`ToroidalChartOverBase`), let `x ∈ U` be a closed point, and let
`φ^h : 𝒪^h_{W, φ x} → 𝒪^h_{U, x}` be the map of henselizations induced by `φ`. For `q ∈ Q` write
`χ̄^q ∈ 𝒪^h_{W, φ x}` for the element sent by `φ^h` to the image of `ψ^* χ^q`. If `ϑ` is a ring
automorphism of `𝒪^h_{W, φ x}` with `ϑ(𝔭) = 𝔭` for every branch `𝔭` of `D_W` at `φ x`
(`IdealSheafData.branches`), then `ϑ(χ̄^q)` is a unit multiple of `χ̄^q` for every `q ∈ Q`.

Here `R = 𝒪^h_{W, φ x}` is a noetherian normal domain in which `χ̄^q ≠ 0`; every height one
prime containing `χ̄^q` is a branch, so `ϑ` fixes every height one prime containing `χ̄^q`; hence
`ϑ(χ̄^q) / χ̄^q` lies in the discrete valuation ring `R_𝔭` at every height one prime `𝔭`, and it
lies in `R` since a noetherian normal domain is the intersection of its localizations at height
one primes. As `R` is noetherian, `χ̄^q ∣ ϑ(χ̄^q)` forces `ϑ(χ̄^q) ∣ χ̄^q`.

## Main results

* `ToroidalChartOverBase.associated_apply_of_forall_map_eq_of_mem_branches`: a ring automorphism
  of `𝒪^h_{W, φ x}` fixing every branch of `D_W` at `φ x` sends each `χ̄^q` to an associate of
  `χ̄^q`.

## Implementation notes

* As in `ToroidalChartOverBase.exists_addSaturated_eq_comap_span_of_mem_branches`, the
  henselizations are arbitrary local algebras `Hw`, `Hx` satisfying `IsLocalRing.IsHenselization`
  over the stalks, and `φ^h` is any ring homomorphism `g : Hw →+* Hx` compatible with the stalk
  map of `φ`. The element `χ̄^q` is described as an element `a ∈ Hw` with `g a = ψ^* χ^q`; since
  `g` is bijective, there is exactly one such `a`.
* "`ϑ(χ̄^q) ∈ R^× · χ̄^q`" is `Associated (χ̄^q) (ϑ (χ̄^q))`.
* Abramovich and Karu state the result for a closed point `w` of a log smooth `W` and a chart
  at `w`, with `x ∈ U` closed over `w`. The chart alone makes `U`, hence `𝒪^h_{W, φ x}`, normal,
  and makes `ψ^* χ^q` and the boundary ideal nonzero near `x` (the map `U ⟶ 𝔸_Q` is smooth,
  hence open, and `k[Q]` is a domain), so log smoothness of `(W, D_W, f)` is not assumed and the
  statement is given for an arbitrary closed point `x ∈ U` and the point `φ x`.

## References

* [D. Abramovich, K. Karu, *Weak semistable reduction in characteristic 0*]
* [Stacks Project, Tag 031T](https://stacks.math.columbia.edu/tag/031T)
* [Stacks Project, Tag 00PD](https://stacks.math.columbia.edu/tag/00PD)
-/

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry

universe u v₁ v₂

namespace MMP

section KrullAux

/-- In a domain, a nonzero prime contained in a prime of height one is equal to it. -/
private lemma eq_of_le_of_height_eq_one_fu {A : Type*} [CommRing A] [IsDomain A] {I q : Ideal A}
    [I.IsPrime] [q.IsPrime] (hI : I ≠ ⊥) (hle : I ≤ q) (hq : q.height = 1) : I = q := by
  by_contra hne
  have : q.FiniteHeight := Ideal.finiteHeight_iff_lt.mpr (Or.inr (by rw [hq]; simp))
  have h1 := Ideal.height_strict_mono_of_isPrime_of_isPrime (lt_of_le_of_ne hle hne)
  rw [hq, ENat.lt_one_iff_eq_zero, Ideal.height_eq_zero_iff_eq_bot] at h1
  exact hI h1

variable {R : Type*} [CommRing R] [IsDomain R] [IsNoetherianRing R] [IsIntegrallyClosed R]

/-- An automorphism fixing a height-one prime `P ∋ a` of a noetherian normal domain sends `a`
into `a R_P`. -/
private theorem exists_mul_eq_apply_fu (ϑ : R ≃+* R) {a : R} (ha : a ≠ 0) (P : Ideal R)
    [P.IsPrime] (hP : P.height = 1) (haP : a ∈ P) (hfix : P.map ϑ = P) :
    ∃ s y : R, s ∉ P ∧ s * ϑ a = y * a := by
  haveI : IsDiscreteValuationRing (Localization.AtPrime P) :=
    MMP.IsLocalization.AtPrime.isDiscreteValuationRing_of_height_eq_one P hP _
  have hmem : ∀ x, ϑ x ∈ P ↔ x ∈ P := by
    intro x
    constructor
    · intro h
      rw [← hfix, Ideal.mem_map_iff_of_surjective _ ϑ.surjective] at h
      obtain ⟨y, hy, hyx⟩ := h
      have : y = x := ϑ.injective hyx
      exact this ▸ hy
    · intro h
      rw [← hfix]
      exact Ideal.mem_map_of_mem _ h
  have hy : P.primeCompl ≤ P.primeCompl.comap (ϑ : R →+* R) := fun s hs h => hs ((hmem s).1 h)
  let ϑ' : Localization.AtPrime P →+* Localization.AtPrime P :=
    IsLocalization.map (Localization.AtPrime P) (ϑ : R →+* R) hy
  have hϑ' : ∀ x, ϑ' (algebraMap R (Localization.AtPrime P) x) =
      algebraMap R (Localization.AtPrime P) (ϑ x) := fun x => IsLocalization.map_eq hy x
  have hinj : Function.Injective (algebraMap R (Localization.AtPrime P)) :=
    IsLocalization.injective _ P.primeCompl_le_nonZeroDivisors
  obtain ⟨π, hπ⟩ := IsDiscreteValuationRing.exists_irreducible (Localization.AtPrime P)
  obtain ⟨n, u, hu⟩ := IsDiscreteValuationRing.eq_unit_mul_pow_irreducible
    ((map_ne_zero_iff _ hinj).2 ha) hπ
  have hπ' := (IsDiscreteValuationRing.irreducible_iff_uniformizer π).1 hπ
  have hπm : ϑ' π ∈ IsLocalRing.maximalIdeal (Localization.AtPrime P) := by
    have hπmax : π ∈ IsLocalRing.maximalIdeal (Localization.AtPrime P) := by
      rw [hπ']; exact Ideal.mem_span_singleton_self _
    obtain ⟨⟨x, s⟩, hxs⟩ := IsLocalization.surj P.primeCompl π
    simp only at hxs
    have hxP : x ∈ P := by
      rw [← IsLocalization.AtPrime.to_map_mem_maximal_iff (Localization.AtPrime P) P x, ← hxs]
      exact Ideal.mul_mem_right _ _ hπmax
    have h2 := congrArg ϑ' hxs
    rw [map_mul, hϑ', hϑ'] at h2
    have hsu : IsUnit (algebraMap R (Localization.AtPrime P) (ϑ s)) :=
      IsLocalization.map_units _ (⟨ϑ s, fun h => s.2 ((hmem s).1 h)⟩ : P.primeCompl)
    intro hunit
    have : IsUnit (algebraMap R (Localization.AtPrime P) (ϑ x)) := by
      rw [← h2]; exact hunit.mul hsu
    exact (IsLocalRing.mem_maximalIdeal _).1
      ((IsLocalization.AtPrime.to_map_mem_maximal_iff (Localization.AtPrime P) P _).2
        ((hmem x).2 hxP)) this
  rw [hπ'] at hπm
  obtain ⟨c, hc⟩ := Ideal.mem_span_singleton'.1 hπm
  have hw : algebraMap R (Localization.AtPrime P) (ϑ a) =
      (ϑ' (u : Localization.AtPrime P) * c ^ n * ((u⁻¹ : (Localization.AtPrime P)ˣ) :
        Localization.AtPrime P)) * algebraMap R (Localization.AtPrime P) a := by
    rw [← hϑ', hu, map_mul, map_pow, ← hc]
    have : ((u⁻¹ : (Localization.AtPrime P)ˣ) : Localization.AtPrime P) *
        (u : Localization.AtPrime P) = 1 := Units.inv_mul u
    calc _ = ϑ' u * (c ^ n * π ^ n) := by ring
      _ = _ := by
        linear_combination (ϑ' (u : Localization.AtPrime P) * c ^ n * π ^ n) * (-this)
  obtain ⟨⟨y, s⟩, hys⟩ := IsLocalization.surj P.primeCompl
    (ϑ' (u : Localization.AtPrime P) * c ^ n * ((u⁻¹ : (Localization.AtPrime P)ˣ) :
        Localization.AtPrime P))
  simp only at hys
  refine ⟨s, y, s.2, hinj ?_⟩
  simp only [map_mul]
  rw [hw, ← mul_assoc, mul_comm (algebraMap R _ (s : R)), hys]

/-- **Hartogs argument.** If an automorphism `ϑ` of a noetherian normal domain fixes every
height-one prime containing `a ≠ 0`, then `a` divides `ϑ a`. -/
private theorem dvd_apply_of_forall_height_one_fu (ϑ : R ≃+* R) {a : R} (ha : a ≠ 0)
    (hfix : ∀ P : Ideal R, P.IsPrime → P.height = 1 → a ∈ P → P.map ϑ = P) : a ∣ ϑ a := by
  have hK : ∀ x : R, x ≠ 0 → algebraMap R (FractionRing R) x ≠ 0 := fun x hx =>
    (map_ne_zero_iff _ (IsFractionRing.injective R (FractionRing R))).2 hx
  have hz : algebraMap R (FractionRing R) (ϑ a) * (algebraMap R (FractionRing R) a)⁻¹ ∈
      (⨅ 𝔭 : PrimeSpectrum R, ⨅ _ : 𝔭.asIdeal.height = 1,
      Localization.subalgebra.ofField (FractionRing R) _
        𝔭.asIdeal.primeCompl_le_nonZeroDivisors) := by
    refine Algebra.mem_iInf.mpr fun 𝔭 => Algebra.mem_iInf.mpr fun h𝔭 => ?_
    haveI := 𝔭.isPrime
    obtain ⟨s, y, hs, hsy⟩ : ∃ s y : R, s ∉ 𝔭.asIdeal ∧ s * ϑ a = y * a := by
      by_cases haP : a ∈ 𝔭.asIdeal
      · exact exists_mul_eq_apply_fu ϑ ha 𝔭.asIdeal h𝔭 haP (hfix _ 𝔭.isPrime h𝔭 haP)
      · exact ⟨a, ϑ a, haP, mul_comm _ _⟩
    have hs0 : s ≠ 0 := fun h => hs (h ▸ 𝔭.asIdeal.zero_mem)
    refine ⟨y, s, hs, ?_⟩
    have := congrArg (algebraMap R (FractionRing R)) hsy
    simp only [map_mul] at this
    rw [← div_eq_mul_inv, ← div_eq_mul_inv, div_eq_div_iff (hK a ha) (hK s hs0)]
    linear_combination this
  rw [MMP.iInf_localization_height_eq_one_eq_bot (FractionRing R), Algebra.mem_bot] at hz
  obtain ⟨b, hb⟩ := hz
  refine ⟨b, ?_⟩
  apply IsFractionRing.injective R (FractionRing R)
  rw [map_mul, hb, mul_left_comm, mul_inv_cancel₀ (hK a ha), mul_one]

private theorem iterate_dvd_fu (e : R ≃+* R) (n : ℕ) {x y : R} (h : x ∣ y) :
    e^[n] x ∣ e^[n] y := by
  induction n with
  | zero => simpa using h
  | succ n ih =>
    rw [Function.iterate_succ_apply', Function.iterate_succ_apply']
    exact map_dvd e ih

/-- In a noetherian ring, `a ∣ ϑ a` implies that `a` and `ϑ a` are associated. -/
private theorem associated_apply_of_dvd_fu (ϑ : R ≃+* R) {a : R} (h : a ∣ ϑ a) :
    Associated a (ϑ a) := by
  refine associated_of_dvd_dvd h ?_
  have hS : ϑ.symm a ∣ a := by
    have := map_dvd ϑ.symm h
    simpa using this
  let f : ℕ →o Ideal R :=
    ⟨fun n => Ideal.span {ϑ.symm^[n] a}, monotone_nat_of_le_succ fun n => by
      rw [Ideal.span_singleton_le_span_singleton, Function.iterate_succ_apply]
      exact iterate_dvd_fu ϑ.symm n hS⟩
  obtain ⟨N, hN⟩ := (monotone_stabilizes_iff_noetherian.2 (inferInstance : IsNoetherian R R)) f
  have h1 := hN (N + 1) (Nat.le_succ N)
  have h2 : ϑ.symm^[N] a ∣ ϑ.symm^[N + 1] a := by
    have : f (N + 1) ≤ f N := h1.symm.le
    exact Ideal.span_singleton_le_span_singleton.1 this
  have h3 := iterate_dvd_fu ϑ N h2
  have e1 : ∀ n x, ϑ^[n] (ϑ.symm^[n] x) = x := fun n x =>
    (ϑ.right_inv.iterate n) x
  rw [Function.iterate_succ_apply, e1, e1] at h3
  have := map_dvd ϑ h3
  simpa using this

end KrullAux

section BoundaryAux

private theorem fromSpec_mem_basicOpen_iff_fu {R : Type u} [CommRing R]
    (x : Spec Γ(Spec (CommRingCat.of R), ⊤)) (s : Γ(Spec (CommRingCat.of R), ⊤)) :
    (isAffineOpen_top (Spec (CommRingCat.of R))).fromSpec x ∈
      (Spec (CommRingCat.of R)).basicOpen s ↔ s ∉ x.asIdeal := by
  have h := (isAffineOpen_top (Spec (CommRingCat.of R))).fromSpec_preimage_basicOpen s
  have h2 : (isAffineOpen_top (Spec (CommRingCat.of R))).fromSpec x ∈
      (Spec (CommRingCat.of R)).basicOpen s ↔
      x ∈ (isAffineOpen_top (Spec (CommRingCat.of R))).fromSpec ⁻¹ᵁ
        (Spec (CommRingCat.of R)).basicOpen s := Iff.rfl
  rw [h2, h]
  exact PrimeSpectrum.mem_basicOpen _ _

private theorem eval_ne_zero_iff_notMem_fu {R : Type u} [CommRing R]
    (x : Spec Γ(Spec (CommRingCat.of R), ⊤)) (s : Γ(Spec (CommRingCat.of R), ⊤)) :
    (Spec (CommRingCat.of R)).evaluation ⊤
      ((isAffineOpen_top (Spec (CommRingCat.of R))).fromSpec x) trivial s ≠ 0 ↔
      s ∉ x.asIdeal :=
  (Scheme.evaluation_ne_zero_iff_mem_basicOpen _ _ _ s).trans (fromSpec_mem_basicOpen_iff_fu x s)

private theorem ι_mem_boundary_ideal_of_forall_fu {k Q : Type u} [Field k] [AddCommMonoid Q]
    [AddMonoid.FG Q] (r : AddMonoidAlgebra k Q)
    (hr : ∀ F : AddSubmonoid Q, F.AddSaturated → F ≠ ⊤ →
      r ∈ Ideal.span (AddMonoidAlgebra.of' k Q '' (F : Set Q)ᶜ)) :
    (Scheme.ΓSpecIso (.of (AddMonoidAlgebra k Q))).inv.hom r ∈
      (monoidToricBoundary k Q).ideal ⟨⊤, isAffineOpen_top _⟩ := by
  unfold monoidToricBoundary
  rw [Scheme.IdealSheafData.vanishingIdeal_ideal, PrimeSpectrum.mem_vanishingIdeal]
  intro x hx
  have hsupp : (isAffineOpen_top (Spec (CommRingCat.of (AddMonoidAlgebra k Q)))).fromSpec x ∈
      ((monoidToricBoundary k Q).support : Set _) := by
    unfold monoidToricBoundary
    rw [Scheme.IdealSheafData.coe_support_vanishingIdeal]
    exact hx
  obtain ⟨F, hFc, hFsat, hFne⟩ :=
    exists_addSaturated_ne_top_of_mem_support_monoidToricBoundary k Q _ hsupp
  have hle : Ideal.span (AddMonoidAlgebra.of' k Q '' (F : Set Q)ᶜ) ≤
      Ideal.comap (Scheme.ΓSpecIso (.of (AddMonoidAlgebra k Q))).inv.hom x.asIdeal := by
    rw [Ideal.span_le]
    rintro _ ⟨q, hq, rfl⟩
    have h1 : ¬ (q ∈ (F : Set Q)) := hq
    rw [hFc] at h1
    exact (eval_ne_zero_iff_notMem_fu x ((Scheme.ΓSpecIso (.of (AddMonoidAlgebra k Q))).inv
      (AddMonoidAlgebra.of' k Q q))).not_left.mp h1
  exact hle (hr F hFsat hFne)

private theorem isUnit_mapDomain_of'_fu {k Q : Type u} [Field k] [AddCommMonoid Q] (q : Q) :
    IsUnit ((AddMonoidAlgebra.mapDomainRingHom k
      (Algebra.GrothendieckAddGroup.of (M := Q))) (AddMonoidAlgebra.of' k Q q)) := by
  refine IsUnit.of_mul_eq_one
    (AddMonoidAlgebra.single (-(Algebra.GrothendieckAddGroup.of (M := Q) q)) 1) ?_
  simp only [AddMonoidAlgebra.of'_apply, AddMonoidAlgebra.mapDomainRingHom_apply,
    AddMonoidAlgebra.mapDomain_single, AddMonoidAlgebra.single_mul_single, mul_one,
    AddMonoidAlgebra.one_def]
  congr 1
  exact add_neg_cancel _

private theorem isUnit_appTop_torus_fu {k Q : Type u} [Field k] [AddCommMonoid Q] (q : Q) :
    IsUnit ((Spec.map (CommRingCat.ofHom (AddMonoidAlgebra.mapDomainRingHom k
      (Algebra.GrothendieckAddGroup.of (M := Q))))).appTop
      ((Scheme.ΓSpecIso (.of (AddMonoidAlgebra k Q))).inv (AddMonoidAlgebra.of' k Q q))) := by
  have hn := Scheme.ΓSpecIso_inv_naturality (CommRingCat.ofHom (AddMonoidAlgebra.mapDomainRingHom k
      (Algebra.GrothendieckAddGroup.of (M := Q))))
  have h3 := congrArg (fun φ => φ.hom (AddMonoidAlgebra.of' k Q q)) hn
  simp only [CommRingCat.hom_comp, RingHom.comp_apply] at h3
  rw [← h3]
  exact (isUnit_mapDomain_of'_fu (k := k) q).map _

/-- A prime of `k[Q]` containing a monomial contains the ideal of the toric boundary. -/
private theorem comap_boundary_ideal_le_of_mem_fu {k Q : Type u} [Field k] [AddCommMonoid Q]
    (q : Q) (𝔮 : Ideal (AddMonoidAlgebra k Q)) [𝔮.IsPrime]
    (hq : AddMonoidAlgebra.of' k Q q ∈ 𝔮) :
    Ideal.comap (Scheme.ΓSpecIso (.of (AddMonoidAlgebra k Q))).inv.hom
      ((monoidToricBoundary k Q).ideal ⟨⊤, isAffineOpen_top _⟩) ≤ 𝔮 := by
  set ι := (Scheme.ΓSpecIso (.of (AddMonoidAlgebra k Q))).inv.hom with hι
  have hbij : Function.Bijective ι := ConcreteCategory.bijective_of_isIso _
  let e : AddMonoidAlgebra k Q ≃+* Γ(Spec (CommRingCat.of (AddMonoidAlgebra k Q)), ⊤) :=
    RingEquiv.ofBijective ι hbij
  let x : Spec Γ(Spec (CommRingCat.of (AddMonoidAlgebra k Q)), ⊤) :=
    ⟨Ideal.comap e.symm.toRingHom 𝔮, Ideal.comap_isPrime _ _⟩
  intro r hr
  unfold monoidToricBoundary at hr
  rw [Ideal.mem_comap, Scheme.IdealSheafData.vanishingIdeal_ideal,
    PrimeSpectrum.mem_vanishingIdeal] at hr
  have hxZ : (isAffineOpen_top (Spec (CommRingCat.of (AddMonoidAlgebra k Q)))).fromSpec x ∈
      closure (Set.range (Spec.map (CommRingCat.ofHom (AddMonoidAlgebra.mapDomainRingHom k
        (Algebra.GrothendieckAddGroup.of (M := Q))))).base)ᶜ := by
    refine subset_closure ?_
    have hs : ι (AddMonoidAlgebra.of' k Q q) ∈ x.asIdeal := by
      show e.symm.toRingHom (ι (AddMonoidAlgebra.of' k Q q)) ∈ 𝔮
      have : e.symm.toRingHom (ι (AddMonoidAlgebra.of' k Q q)) = AddMonoidAlgebra.of' k Q q :=
        e.symm_apply_apply _
      rw [this]
      exact hq
    rintro ⟨t, ht⟩
    have hu := isUnit_appTop_torus_fu (k := k) q
    have h1 : (Spec.map (CommRingCat.ofHom (AddMonoidAlgebra.mapDomainRingHom k
        (Algebra.GrothendieckAddGroup.of (M := Q))))) ⁻¹ᵁ
        (Spec (CommRingCat.of (AddMonoidAlgebra k Q))).basicOpen (ι (AddMonoidAlgebra.of' k Q q))
        = ⊤ := by
      rw [Scheme.preimage_basicOpen]
      exact Scheme.basicOpen_of_isUnit _ hu
    have h2 : t ∈ (Spec.map (CommRingCat.ofHom (AddMonoidAlgebra.mapDomainRingHom k
        (Algebra.GrothendieckAddGroup.of (M := Q))))) ⁻¹ᵁ
        (Spec (CommRingCat.of (AddMonoidAlgebra k Q))).basicOpen (ι (AddMonoidAlgebra.of' k Q q)) := by
      rw [h1]; trivial
    have h3 : (isAffineOpen_top (Spec (CommRingCat.of (AddMonoidAlgebra k Q)))).fromSpec x ∈
        (Spec (CommRingCat.of (AddMonoidAlgebra k Q))).basicOpen (ι (AddMonoidAlgebra.of' k Q q)) := by
      rw [← ht]; exact h2
    exact (fromSpec_mem_basicOpen_iff_fu x _).1 h3 hs
  have := hr x hxZ
  have h4 : e.symm.toRingHom (ι r) ∈ 𝔮 := this
  have h5 : e.symm.toRingHom (ι r) = r := e.symm_apply_apply _
  rwa [h5] at h4

/-- In a finitely generated monoid there is an element outside every proper saturated face. -/
private theorem exists_notMem_of_addSaturated_fu (Q : Type*) [AddCommMonoid Q] [AddMonoid.FG Q] :
    ∃ s : Q, ∀ F : AddSubmonoid Q, F.AddSaturated → F ≠ ⊤ → s ∉ F := by
  classical
  obtain ⟨S₀, hS₀, hfin⟩ := AddMonoid.fg_iff.1 ‹AddMonoid.FG Q›
  let S : Finset Q := hfin.toFinset
  have hS : AddSubmonoid.closure (S : Set Q) = ⊤ := by simpa [S] using hS₀
  refine ⟨∑ i ∈ S, i, fun F hF hne hs => hne ?_⟩
  have key : ∀ T : Finset Q, (∑ i ∈ T, i) ∈ F → ∀ i ∈ T, i ∈ F := by
    intro T
    induction T using Finset.induction_on with
    | empty => simp
    | insert a T ha ih =>
      intro h i hi
      rw [Finset.sum_insert ha] at h
      obtain ⟨h1, h2⟩ := hF h
      rcases Finset.mem_insert.1 hi with rfl | hi
      · exact h1
      · exact ih h2 i hi
  rw [eq_top_iff, ← hS, AddSubmonoid.closure_le]
  exact fun i hi => key S hs i hi

end BoundaryAux

section StalkAux

private noncomputable def baseChartMap_fu {k : Type u} [Field k] {B : Scheme.{u}}
    (sB : B ⟶ Spec (.of k)) (V : B.Opens) {r : ℕ} (u : Fin r → Γ(B, V)) :
    V.toScheme ⟶ Spec (CommRingCat.of (AddMonoidAlgebra k (ULift.{u} (Fin r) →₀ ℕ))) :=
  V.toScheme.toSpecΓ ≫ Spec.map (CommRingCat.ofHom
      (MvPolynomial.eval₂Hom ((Scheme.ΓSpecIso (.of k)).inv ≫ (V.ι ≫ sB).appTop).hom
        fun i : ULift.{u} (Fin r) ↦ V.topIso.inv (u i.down)) :
        CommRingCat.of (AddMonoidAlgebra k (ULift.{u} (Fin r) →₀ ℕ)) ⟶ Γ(V.toScheme, ⊤))

private noncomputable abbrev affineSpaceToBase_fu {k : Type u} [Field k] (r : ℕ) :
    Spec (CommRingCat.of (AddMonoidAlgebra k (ULift.{u} (Fin r) →₀ ℕ))) ⟶ Spec (.of k) :=
  Spec.map (CommRingCat.ofHom (algebraMap k (AddMonoidAlgebra k (ULift.{u} (Fin r) →₀ ℕ))))

private theorem baseChartMap_comp_fu {k : Type u} [Field k] {B : Scheme.{u}}
    (sB : B ⟶ Spec (.of k)) (V : B.Opens) {r : ℕ} (u : Fin r → Γ(B, V)) :
    baseChartMap_fu sB V u ≫ affineSpaceToBase_fu r = V.ι ≫ sB := by
  have h1 : (CommRingCat.ofHom (algebraMap k (AddMonoidAlgebra k (ULift.{u} (Fin r) →₀ ℕ)))) ≫
      CommRingCat.ofHom
        (MvPolynomial.eval₂Hom ((Scheme.ΓSpecIso (.of k)).inv ≫ (V.ι ≫ sB).appTop).hom
        fun i : ULift.{u} (Fin r) ↦ V.topIso.inv (u i.down)) =
      (Scheme.ΓSpecIso (.of k)).inv ≫ (V.ι ≫ sB).appTop := by
    ext x
    simp [MvPolynomial.algebraMap_eq]
  dsimp only [baseChartMap_fu, affineSpaceToBase_fu]
  rw [Category.assoc]
  erw [← Spec.map_comp]
  erw [h1]
  rw [Spec.map_comp]
  exact (by
    intro X R s
    rw [← Scheme.toSpecΓ_naturality_assoc]
    simp : ∀ (X : Scheme.{u}) (R : CommRingCat.{u}) (s : X ⟶ Spec R),
      X.toSpecΓ ≫ Spec.map (s.appTop) ≫ Spec.map (Scheme.ΓSpecIso R).inv = s) _ _ _

private theorem locallyOfFiniteType_affineSpaceToBase_fu {k : Type u} [Field k] (r : ℕ) :
    LocallyOfFiniteType (affineSpaceToBase_fu.{u} (k := k) r) := by
  rw [affineSpaceToBase_fu, HasRingHomProperty.Spec_iff (P := @LocallyOfFiniteType)]
  exact RingHom.finiteType_algebraMap.2 inferInstance

private theorem locallyOfFiniteType_ι_comp_fu {k : Type u} [Field k] {B : Scheme.{u}}
    (sB : B ⟶ Spec (.of k)) (V : B.Opens) {r : ℕ} (u : Fin r → Γ(B, V))
    {DB : Mori.Divisor B} {b : B}
    (hV : IsBaseChart sB DB b V u) : LocallyOfFiniteType (V.ι ≫ sB) := by
  haveI : Smooth (baseChartMap_fu sB V u) := hV.smooth
  rw [← baseChartMap_comp_fu sB V u]
  haveI h1 : LocallyOfFinitePresentation (baseChartMap_fu sB V u) := inferInstance
  haveI h1' : LocallyOfFiniteType (baseChartMap_fu sB V u) := inferInstance
  haveI h2 := locallyOfFiniteType_affineSpaceToBase_fu.{u} (k := k) r
  exact locallyOfFiniteType_comp _ _

/-- The source of a toroidal chart is locally of finite type over `k`. -/
private theorem ToroidalChartOverBase.locallyOfFiniteType_fu {k : Type u} [Field k]
    {B W : Scheme.{u}} {sB : B ⟶ Spec (.of k)} {DB : Mori.Divisor B} {f : W ⟶ B}
    {DW : W.IdealSheafData} {w : W} (c : ToroidalChartOverBase sB DB f DW w) :
    LocallyOfFiniteType ((c.φ ≫ f) ≫ sB) := by
  haveI := c.etale_ψ
  haveI := locallyOfFiniteType_ι_comp_fu sB c.V c.u c.isBaseChart
  haveI : AddMonoid.FG c.Q := inferInstance
  haveI : LocallyOfFiniteType (Spec.map (CommRingCat.ofHom
      (AddMonoidAlgebra.mapDomainRingHom k c.θ))) := by
    rw [HasRingHomProperty.Spec_iff (P := @LocallyOfFiniteType)]
    refine RingHom.FiniteType.of_comp_finiteType
      (f := algebraMap k (AddMonoidAlgebra k (ULift.{u} (Fin c.r) →₀ ℕ))) ?_
    have : (AddMonoidAlgebra.mapDomainRingHom k c.θ).comp
        (algebraMap k (AddMonoidAlgebra k (ULift.{u} (Fin c.r) →₀ ℕ))) =
        algebraMap k (AddMonoidAlgebra k c.Q) :=
      (AddMonoidAlgebra.mapDomainAlgHom k k c.θ).comp_algebraMap
    show ((AddMonoidAlgebra.mapDomainRingHom k c.θ).comp
        (algebraMap k (AddMonoidAlgebra k (ULift.{u} (Fin c.r) →₀ ℕ)))).FiniteType
    rw [this]
    exact RingHom.finiteType_algebraMap.2 (AddMonoidAlgebra.finiteType_of_fg k c.Q)
  have e := c.pr_comp_ψ
  rw [← e]
  simp only [Category.assoc]
  infer_instance

/-- The stalk of `f⁻¹I · 𝒪_Y` at `y` is generated by the image of the stalk of `I` at `f y`. -/
private theorem stalk_comap_fu {X Y : Scheme.{u}} (I : X.IdealSheafData) (f : Y ⟶ X) (y : Y) :
    IdealSheafData.stalk (I.comap f) y =
      (IdealSheafData.stalk I (f y)).map (f.stalkMap y).hom := by
  obtain ⟨U, hU, hyU, -⟩ :=
    exists_isAffineOpen_mem_and_subset (X := X) (x := f y) (U := ⊤) (by simp)
  obtain ⟨V, hV, hyV, hVU⟩ :=
    exists_isAffineOpen_mem_and_subset (X := Y) (x := y) (U := f ⁻¹ᵁ U) hyU
  rw [IdealSheafData.stalk_eq_map_germ _ y ⟨V, hV⟩ hyV,
    IdealSheafData.stalk_eq_map_germ _ (f y) ⟨U, hU⟩ hyU,
    Stacks.IdealSheaf.ideal_comap_appLE I f ⟨U, hU⟩ ⟨V, hV⟩ hVU, Ideal.map_map, Ideal.map_map]
  congr 1
  ext t
  simp only [RingHom.comp_apply, Scheme.Hom.germ_stalkMap_apply, Scheme.Hom.appLE,
    CommRingCat.comp_apply]
  exact TopCat.Presheaf.germ_res_apply _ _ _ _ _

/-- The stalk of `ρ⁻¹I` at `y`, for a morphism `ρ` to an affine scheme, is generated by the
image of the ideal of `I` over `⊤` under the stalk map composed with global sections. -/
private theorem stalk_comap_top_fu {Y : Scheme.{u}} {X : Scheme.{u}} [IsAffine X]
    (I : X.IdealSheafData) (ρ : Y ⟶ X) (y : Y) :
    IdealSheafData.stalk (I.comap ρ) y =
      (I.ideal ⟨⊤, isAffineOpen_top X⟩).map
        ((Y.presheaf.germ ⊤ y trivial).hom.comp (Scheme.Hom.appTop ρ).hom) := by
  rw [stalk_comap_fu, IdealSheafData.stalk_eq_map_germ _ (ρ y) ⟨⊤, isAffineOpen_top X⟩ trivial,
    Ideal.map_map]
  congr 1
  ext t
  exact Scheme.Hom.germ_stalkMap_apply ρ ⊤ y trivial t

end StalkAux

/-- **Automorphisms fixing the branches fix the monomials up to units.** Let
`c = (V, u, Q, θ, m, φ, ψ)` be a toroidal chart of `(W, D_W, f)` over an algebraically closed
field `k`, `x ∈ U` a closed point, `Hw`, `Hx` henselizations of `𝒪_{W, φ x}` and `𝒪_{U, x}` and
`g : Hw →+* Hx` compatible with the stalk map of `φ`. If `ϑ` is a ring automorphism of `Hw` with
`ϑ(𝔭) = 𝔭` for every branch `𝔭` of `D_W` at `φ x`, then for every `q ∈ Q` the element
`χ̄^q = g⁻¹(ψ^* χ^q)` of `Hw` is associated to `ϑ(χ̄^q)`. -/
@[mmp "lem_tzn1_cb_branches_fixed_units"]
public theorem ToroidalChartOverBase.associated_apply_of_forall_map_eq_of_mem_branches
    {k : Type u} [Field k] [IsAlgClosed k] {B W : Scheme.{u}} {sB : B ⟶ Spec (.of k)}
    {DB : Mori.Divisor B} {f : W ⟶ B} {DW : W.IdealSheafData} {w : W}
    (c : ToroidalChartOverBase sB DB f DW w) {x : c.U} (hx : IsClosed ({x} : Set c.U))
    (Hw : Type v₁) [CommRing Hw] [IsLocalRing Hw] [Algebra (W.presheaf.stalk (c.φ x)) Hw]
    [IsLocalRing.IsHenselization (W.presheaf.stalk (c.φ x))
      (IsLocalRing.ResidueField (W.presheaf.stalk (c.φ x))) Hw]
    (Hx : Type v₂) [CommRing Hx] [IsLocalRing Hx] [Algebra (c.U.presheaf.stalk x) Hx]
    [IsLocalRing.IsHenselization (c.U.presheaf.stalk x)
      (IsLocalRing.ResidueField (c.U.presheaf.stalk x)) Hx]
    (g : Hw →+* Hx)
    (hg : g.comp (algebraMap (W.presheaf.stalk (c.φ x)) Hw) =
      (algebraMap (c.U.presheaf.stalk x) Hx).comp (c.φ.stalkMap x).hom)
    (ϑ : Hw ≃+* Hw)
    (hϑ : ∀ 𝔭 ∈ IdealSheafData.branches DW (c.φ x) Hw, 𝔭.map ϑ = 𝔭) :
    -- the projection `M = V ×_{𝔸^r} 𝔸_Q × 𝔸^m ⟶ 𝔸_Q`
    let prQ : 𝔸(ULift.{u} (Fin c.m); _) ⟶ Spec (.of (AddMonoidAlgebra k c.Q)) :=
      (𝔸(ULift.{u} (Fin c.m); _) ↘ _) ≫ pullback.snd
        (c.V.toScheme.toSpecΓ ≫ Spec.map (CommRingCat.ofHom
          (MvPolynomial.eval₂Hom ((Scheme.ΓSpecIso (.of k)).inv ≫ (c.V.ι ≫ sB).appTop).hom
            fun i : ULift.{u} (Fin c.r) ↦ c.V.topIso.inv (c.u i.down)) :
            CommRingCat.of (AddMonoidAlgebra k (ULift.{u} (Fin c.r) →₀ ℕ)) ⟶
              Γ(c.V.toScheme, ⊤)))
        (Spec.map (CommRingCat.ofHom (AddMonoidAlgebra.mapDomainRingHom k c.θ)))
    -- the image of `ψ^* χ^q` in the henselization `𝒪^h_{U,x}`
    let χ : c.Q → Hx := fun q ↦ algebraMap (c.U.presheaf.stalk x) Hx
      (c.U.presheaf.germ ⊤ x trivial ((c.ψ ≫ prQ).appTop
        ((Scheme.ΓSpecIso (.of (AddMonoidAlgebra k c.Q))).inv (AddMonoidAlgebra.of' k c.Q q))))
    ∀ (q : c.Q) (a : Hw), g a = χ q → Associated a (ϑ a) := by
  intro prQ χ q a hga
  haveI := c.etale_φ
  haveI := c.locallyOfFiniteType_fu
  have hbij : Function.Bijective g :=
    bijective_of_isHenselization_of_etale ((c.φ ≫ f) ≫ sB) (f ≫ sB) c.φ
      (Category.assoc _ _ _).symm hx Hw Hx g hg
  obtain ⟨hN, hD, hI, hne⟩ := c.isNoetherianRing_and_isDomain_and_isIntegrallyClosed_and_ne_zero
    x Hw Hx
  haveI := hN
  haveI := hD
  haveI := hI
  have hne' : ∀ q, χ q ≠ 0 := hne
  have ha0 : a ≠ 0 := fun h => hne' q (by rw [← hga, h, map_zero])
  let e : Hw ≃+* Hx := RingEquiv.ofBijective g hbij
  set ι : AddMonoidAlgebra k c.Q →+* Γ(Spec (CommRingCat.of (AddMonoidAlgebra k c.Q)), ⊤) :=
    (Scheme.ΓSpecIso (.of (AddMonoidAlgebra k c.Q))).inv.hom with hι
  set σ : AddMonoidAlgebra k c.Q →+* c.U.presheaf.stalk x :=
    ((c.U.presheaf.germ ⊤ x trivial).hom.comp (Scheme.Hom.appTop (c.ψ ≫ prQ)).hom).comp ι with hσ
  set Ib : Ideal (AddMonoidAlgebra k c.Q) :=
    Ideal.comap ι ((monoidToricBoundary k c.Q).ideal ⟨⊤, isAffineOpen_top _⟩) with hIb
  set E : Ideal Hw := (IdealSheafData.stalk DW (c.φ x)).map
    (algebraMap (W.presheaf.stalk (c.φ x)) Hw) with hE
  have hEq : Ideal.map g E =
      Ideal.map ((algebraMap (c.U.presheaf.stalk x) Hx).comp σ) Ib := by
    rw [hE, Ideal.map_map, hg, ← Ideal.map_map, ← stalk_comap_fu, c.comap_eq,
      ← Scheme.IdealSheafData.comap_comp, stalk_comap_top_fu]
    have hsurj : Function.Surjective ι := (ConcreteCategory.bijective_of_isIso _).2
    rw [← Ideal.map_comap_of_surjective ι hsurj
      ((monoidToricBoundary k c.Q).ideal ⟨⊤, isAffineOpen_top _⟩)]
    rw [Ideal.map_map, Ideal.map_map]
    rfl
  set ρ'' : AddMonoidAlgebra k c.Q →+* Hw :=
    (e.symm : Hx →+* Hw).comp ((algebraMap (c.U.presheaf.stalk x) Hx).comp σ) with hρ''
  have hcomp : (e.symm : Hx →+* Hw).comp g = RingHom.id Hw := by
    ext y; exact e.symm_apply_apply y
  have hEρ : E = Ideal.map ρ'' Ib := by
    calc E = Ideal.map (RingHom.id Hw) E := (Ideal.map_id E).symm
      _ = Ideal.map ((e.symm : Hx →+* Hw).comp g) E := by rw [hcomp]
      _ = Ideal.map (e.symm : Hx →+* Hw) (Ideal.map g E) := (Ideal.map_map _ _).symm
      _ = _ := by rw [hEq, Ideal.map_map]
  have hAP : ∀ P : Ideal Hw, P.IsPrime → a ∈ P → E ≤ P := by
    intro P hP haP
    haveI := hP
    haveI : (Ideal.comap ρ'' P).IsPrime := Ideal.comap_isPrime _ _
    have hq : AddMonoidAlgebra.of' k c.Q q ∈ Ideal.comap ρ'' P := by
      rw [Ideal.mem_comap]
      have : ρ'' (AddMonoidAlgebra.of' k c.Q q) = a := by
        have h1 : (algebraMap (c.U.presheaf.stalk x) Hx).comp σ
            (AddMonoidAlgebra.of' k c.Q q) = χ q := rfl
        show (e.symm : Hx →+* Hw) (((algebraMap (c.U.presheaf.stalk x) Hx).comp σ)
          (AddMonoidAlgebra.of' k c.Q q)) = a
        rw [h1, ← hga]
        exact e.symm_apply_apply a
      rw [this]; exact haP
    have hle : Ib ≤ Ideal.comap ρ'' P :=
      comap_boundary_ideal_le_of_mem_fu q (Ideal.comap ρ'' P) hq
    rw [hEρ]
    exact Ideal.map_le_iff_le_comap.2 hle
  obtain ⟨s, hs⟩ := exists_notMem_of_addSaturated_fu c.Q
  have hsIb : AddMonoidAlgebra.of' k c.Q s ∈ Ib :=
    ι_mem_boundary_ideal_of_forall_fu _ fun F _ _ => Ideal.subset_span ⟨s, hs F ‹_› ‹_›, rfl⟩
  have hyE : ρ'' (AddMonoidAlgebra.of' k c.Q s) ∈ E := by
    rw [hEρ]; exact Ideal.mem_map_of_mem _ hsIb
  have hy0 : ρ'' (AddMonoidAlgebra.of' k c.Q s) ≠ 0 := by
    intro h
    apply hne' s
    have h1 : (algebraMap (c.U.presheaf.stalk x) Hx).comp σ
        (AddMonoidAlgebra.of' k c.Q s) = χ s := rfl
    have h2 : e.symm (χ s) = 0 := by rw [← h1]; exact h
    exact e.symm.map_eq_zero_iff.1 h2
  have hEne : E ≠ ⊥ := fun h => hy0 (by simpa [h] using hyE)
  have hfix : ∀ P : Ideal Hw, P.IsPrime → P.height = 1 → a ∈ P → P.map ϑ = P := by
    intro P hP hP1 haP
    haveI := hP
    apply hϑ
    refine ⟨⟨hP, hAP P hP haP⟩, fun Q' hQ' hQP => ?_⟩
    haveI := hQ'.1
    have hQ0 : Q' ≠ ⊥ := fun h => hEne (le_bot_iff.1 (h ▸ hQ'.2))
    exact (eq_of_le_of_height_eq_one_fu hQ0 hQP hP1).ge
  exact associated_apply_of_dvd_fu ϑ (dvd_apply_of_forall_height_one_fu ϑ ha0 hfix)

end MMP
