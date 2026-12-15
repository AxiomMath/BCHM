module
public import Mathlib
public import MMP.Attr
public import MMP.AlgebraicGeometry.Toroidal.BaseChart
public import MMP.AlgebraicGeometry.Toroidal.SncBase.BaseModification
import all MMP.AlgebraicGeometry.Toroidal.SncBase.BaseChartExists
public import MMP.AlgebraicGeometry.Variety.SmoothEmbedding

/-!
# Pulling back base charts along a base modification

Let `β : (B'', D'') ⟶ (B, D_B)` be a base modification of SNC bases (`IsBaseModification`),
`b'' ∈ B''` and `(V, u_1, …, u_r)` a base chart of `(B, D_B)` at `β(b'')` (`IsBaseChart`). Then
there is a base chart `(V'', v_1, …, v_{r''})` of `(B'', D'')` at `b''` with `V''` affine and
irreducible, `V'' ⊆ β⁻¹(V)` and every `v_j` vanishing at `b''`, together with exponents
`a_{ij} ∈ ℕ` and units `ε_i ∈ 𝒪(V'')^×` such that `β^* u_i |_{V''} = ε_i ∏_j v_j^{a_{ij}}`.

The proof takes a base chart at `b''` whose functions cut out the components of `D''` through
`b''`, shrinks it to an affine neighbourhood inside `β⁻¹(V)`, and shows that the `v_j` are prime
elements of the noetherian domain `𝒪(V'')` (the coordinate hyperplanes of a smooth chart are
reduced, and `V(v_j)` is an open part of an irreducible prime divisor). Every prime of `𝒪(V'')`
containing `β^* u_i` contains some `v_j`, because `β⁻¹(D_B) ⊆ D''`; stripping off the prime
factors `v_j` and applying Krull's principal ideal theorem to the remaining cofactor shows that
it is a unit.

## Main results

* `IsBaseModification.exists_isBaseChart_map_eq_unit_mul_prod_pow`: the pullback of a base chart
  along a base modification `(B'', D'') ⟶ (B, D_B)` is, near any point, a unit times a monomial
  in a base chart of `(B'', D'')`.

## Implementation notes

* The pullback `β^* u_i |_{V''}` is `β.app V (u i)` restricted from `β⁻¹(V)` to `V''`.
* "`v_j(b'') = 0`" is `b'' ∉ B''.basicOpen (v j)`, i.e. the germ of `v_j` at `b''` is not a unit.
* Abramovich and Karu [AK00] work over `ℂ`; the statement here is made over any perfect field,
  which is what the existence of base charts at a point of an SNC base requires.
* Abramovich and Karu obtain the units from Hartogs' theorem and discrete valuation rings at
  height-one primes. Here the unit property is obtained instead by dividing out the prime elements
  `v_j` and applying Krull's height theorem, which only needs `𝒪(V'')` to be a noetherian domain.

## References

* [D. Abramovich, K. Karu, *Weak semistable reduction in characteristic 0*][AK00]
-/

open CategoryTheory AlgebraicGeometry

universe u

namespace MMP

/-- The morphism `u = (u_1, …, u_r) : V ⟶ 𝔸^r` of a base chart. -/
private noncomputable abbrev uMap' (k : Type u) [Field k] {B : Scheme.{u}} (sB : B ⟶ Spec (.of k))
    (V : B.Opens) {r : ℕ} (u : Fin r → Γ(B, V)) :
    V.toScheme ⟶ Spec (CommRingCat.of (AddMonoidAlgebra k (ULift.{u} (Fin r) →₀ ℕ))) :=
  V.toScheme.toSpecΓ ≫ Spec.map (CommRingCat.ofHom
    (MvPolynomial.eval₂Hom ((Scheme.ΓSpecIso (.of k)).inv ≫ (V.ι ≫ sB).appTop).hom
      fun i : ULift.{u} (Fin r) ↦ V.topIso.inv (u i.down)) :
      CommRingCat.of (AddMonoidAlgebra k (ULift.{u} (Fin r) →₀ ℕ)) ⟶ Γ(V.toScheme, ⊤))

private theorem uMap'_restrict {k : Type u} [Field k] {B : Scheme.{u}} (sB : B ⟶ Spec (.of k))
    {V V' : B.Opens} (h : V' ≤ V) {r : ℕ} (u : Fin r → Γ(B, V)) :
    uMap' k sB V' (fun i => B.presheaf.map (homOfLE h).op (u i)) =
      Scheme.homOfLE B h ≫ uMap' k sB V u := by
  unfold uMap'
  rw [← Category.assoc (Scheme.homOfLE B h), Scheme.toSpecΓ_naturality, Category.assoc]
  erw [← Spec.map_comp]
  congr 2
  have htop : Scheme.Hom.appTop (V'.ι ≫ sB) =
      Scheme.Hom.appTop (V.ι ≫ sB) ≫ Scheme.Hom.appTop (Scheme.homOfLE B h) := by
    rw [← Scheme.Hom.comp_appTop, ← Category.assoc, Scheme.homOfLE_ι]
  refine CommRingCat.hom_ext ?_
  show _ = ((Scheme.Hom.appTop (Scheme.homOfLE B h)).hom.comp (MvPolynomial.eval₂Hom _ _))
  rw [MvPolynomial.comp_eval₂Hom, CommRingCat.hom_ofHom]
  congr 1
  · rw [htop]; rfl
  · funext i
    exact (Helpers_lem_tsr_snc_chart_exists.appTop_homOfLE_topIso_inv V V' h (u i.down)).symm

/-- A base chart restricts to a base chart on any smaller open neighbourhood of the point. -/
private theorem IsBaseChart.restrict {k : Type u} [Field k] {B : Scheme.{u}}
    {sB : B ⟶ Spec (.of k)} {D : Mori.Divisor B} {b : B} {V : B.Opens} {r : ℕ}
    {u : Fin r → Γ(B, V)} (hc : IsBaseChart sB D b V u) {V' : B.Opens} (h : V' ≤ V)
    (hb : b ∈ V') :
    IsBaseChart sB D b V' (fun i => B.presheaf.map (homOfLE h).op (u i)) := by
  refine ⟨hb, ?_, ?_⟩
  · show Smooth (uMap' k sB V' (fun i => B.presheaf.map (homOfLE h).op (u i)))
    rw [uMap'_restrict]
    haveI : Smooth (uMap' k sB V u) := hc.smooth
    infer_instance
  · show (monoidToricBoundary k (ULift.{u} (Fin r) →₀ ℕ)).comap
      (uMap' k sB V' (fun i => B.presheaf.map (homOfLE h).op (u i))) = _
    rw [uMap'_restrict, Scheme.IdealSheafData.comap_comp]
    have h1 := hc.comap_monoidToricBoundary
    rw [h1, ← Scheme.IdealSheafData.comap_comp, Scheme.homOfLE_ι]

private theorem IsBaseChart.preimage_supp_eq_iUnion {k : Type u} [Field k] {B : Scheme.{u}}
    {sB : B ⟶ Spec (.of k)} {D : Mori.Divisor B} {b : B} {V : B.Opens} {r : ℕ}
    {u : Fin r → Γ(B, V)} (hc : IsBaseChart sB D b V u) :
    V.ι.base ⁻¹' (D.supp : Set B) =
      ⋃ i, V.toScheme.zeroLocus {V.topIso.inv.hom (u i)} := by
  have h1 := congrArg (fun J : V.toScheme.IdealSheafData => (J.support : Set V.toScheme))
    hc.comap_monoidToricBoundary
  simp only [Scheme.IdealSheafData.support_comap] at h1
  have h2 := preimage_support_monoidToricBoundary (V.ι ≫ sB) (r := r)
    (fun i : ULift.{u} (Fin r) ↦ V.topIso.inv.hom (u i.down))
  have h3 : V.ι.base ⁻¹' (D.supp : Set B) =
      V.toScheme.zeroLocus {∏ i : ULift.{u} (Fin r), V.topIso.inv.hom (u i.down)} := by
    refine Eq.trans ?_ (h1.symm.trans h2)
    show V.ι.base ⁻¹' (D.supp : Set B) = V.ι.base ⁻¹' (((Mori.DivisorWithCoeffs.suppIdeal D).support : TopologicalSpace.Closeds B) : Set B)
    unfold Mori.DivisorWithCoeffs.suppIdeal
    rw [Scheme.IdealSheafData.coe_support_vanishingIdeal]
  rw [h3]
  have hprod : ∏ i : ULift.{u} (Fin r), V.topIso.inv.hom (u i.down) =
        ∏ a : Fin r, V.topIso.inv.hom (u a) :=
      Fintype.prod_equiv Equiv.ulift _ _ fun i => rfl
  rw [hprod, Helpers_lem_tsr_snc_chart_exists.zeroLocus_prod_eq_iUnion]

/-- On the chart, a point lies in `Supp D` iff one of the coordinates `u_i` vanishes there. -/
private theorem IsBaseChart.mem_supp_iff {k : Type u} [Field k] {B : Scheme.{u}}
    {sB : B ⟶ Spec (.of k)} {D : Mori.Divisor B} {b : B} {V : B.Opens} {r : ℕ}
    {u : Fin r → Γ(B, V)} (hc : IsBaseChart sB D b V u) {x : B} (hx : x ∈ V) :
    x ∈ (D.supp : Set B) ↔ ∃ i, x ∉ B.basicOpen (u i) := by
  have e := hc.preimage_supp_eq_iUnion
  have h : x ∈ (D.supp : Set B) ↔ (⟨x, hx⟩ : V.toScheme) ∈
      ⋃ i, V.toScheme.zeroLocus {V.topIso.inv.hom (u i)} := by
    rw [← e]; exact Iff.rfl
  refine h.trans (Set.mem_iUnion.trans (exists_congr fun i => ?_))
  refine (mem_zeroLocus_iff_of_mem V (u i) ⟨x, hx⟩).symm.trans ?_
  rw [Scheme.mem_zeroLocus_iff]
  simp only [Set.mem_singleton_iff, forall_eq]

private theorem uMap'_appTop_coord {k : Type u} [Field k] {B : Scheme.{u}} (sB : B ⟶ Spec (.of k))
    (V : B.Opens) {r : ℕ} (u : Fin r → Γ(B, V)) (j : Fin r) :
    (uMap' k sB V u).appTop
      ((Scheme.ΓSpecIso (CommRingCat.of (AddMonoidAlgebra k (ULift.{u} (Fin r) →₀ ℕ)))).inv
        (MvPolynomial.X ⟨j⟩ : MvPolynomial (ULift.{u} (Fin r)) k)) = V.topIso.inv (u j) := by
  set φ : CommRingCat.of (AddMonoidAlgebra k (ULift.{u} (Fin r) →₀ ℕ)) ⟶ Γ(V.toScheme, ⊤) :=
    CommRingCat.ofHom (MvPolynomial.eval₂Hom ((Scheme.ΓSpecIso (.of k)).inv ≫ (V.ι ≫ sB).appTop).hom
      fun i : ULift.{u} (Fin r) ↦ V.topIso.inv (u i.down)) with hφ
  have h := congrArg (fun g => g.hom (MvPolynomial.X ⟨j⟩ : MvPolynomial (ULift.{u} (Fin r)) k))
    (Scheme.ΓSpecIso_inv_naturality φ)
  simp only [CommRingCat.hom_comp, RingHom.comp_apply] at h
  rw [Scheme.Hom.comp_appTop, CommRingCat.comp_apply, Scheme.toSpecΓ_appTop]
  erw [← h]
  rw [Iso.inv_hom_id_apply]
  rw [hφ]
  exact MvPolynomial.eval₂Hom_X' _ _ _

/-- The value at the top affine open of the ideal sheaf generated by an ideal of global
sections. -/
private theorem ofIdealTop_ideal_top {Y : Scheme.{u}} [IsAffine Y] (I : Ideal Γ(Y, ⊤)) :
    (Scheme.IdealSheafData.ofIdealTop I).ideal ⟨⊤, isAffineOpen_top Y⟩ = I := by
  rw [Scheme.IdealSheafData.ofIdealTop_ideal]
  simp

/-- For an affine scheme, the ideal sheaf generated by a section with radical principal ideal is
radical. -/
private theorem radical_ofIdealTop_span {Y : Scheme.{u}} [IsAffine Y] (a : Γ(Y, ⊤))
    (ha : (Ideal.span {a}).IsRadical) :
    (Scheme.IdealSheafData.ofIdealTop (Ideal.span {a})).radical =
      Scheme.IdealSheafData.ofIdealTop (Ideal.span {a}) := by
  refine Helpers_lem_tsr_res2_chart_boundary_ideal.ext_of_isAffine_top ?_
  rw [Scheme.IdealSheafData.radical_ideal, ofIdealTop_ideal_top]
  exact ha.radical

/-- **Reducedness of the coordinate hyperplanes of a base chart.** On an affine base chart, the
principal ideal generated by a coordinate `u_j` is radical. -/
private theorem IsBaseChart.isRadical_span {k : Type u} [Field k] {B : Scheme.{u}}
    {sB : B ⟶ Spec (.of k)} {D : Mori.Divisor B} {b : B} {V : B.Opens} {r : ℕ}
    {u : Fin r → Γ(B, V)} (hc : IsBaseChart sB D b V u) (hV : IsAffineOpen V) (j : Fin r) :
    (Ideal.span {V.topIso.inv.hom (u j)}).IsRadical := by
  haveI : IsAffine V.toScheme := hV
  haveI hs : Smooth (uMap' k sB V u) := hc.smooth
  let R := AddMonoidAlgebra k (ULift.{u} (Fin r) →₀ ℕ)
  let a : Γ(Spec (CommRingCat.of R), ⊤) := (Scheme.ΓSpecIso (CommRingCat.of R)).inv
    (MvPolynomial.X ⟨j⟩ : MvPolynomial (ULift.{u} (Fin r)) k)
  have hXp : (Ideal.span {(MvPolynomial.X ⟨j⟩ : MvPolynomial (ULift.{u} (Fin r)) k)}).IsPrime :=
    (Ideal.span_singleton_prime (MvPolynomial.X_ne_zero _)).2 MvPolynomial.X_prime
  have hap : (Ideal.span {a}).IsPrime := by
    have := Ideal.map_isPrime_of_equiv (Scheme.ΓSpecIso (CommRingCat.of R)).commRingCatIsoToRingEquiv.symm
      (I := Ideal.span {(MvPolynomial.X ⟨j⟩ : MvPolynomial (ULift.{u} (Fin r)) k)})
    rwa [Ideal.map_span, Set.image_singleton] at this
  have hI := radical_ofIdealTop_span a hap.isRadical
  set I := Scheme.IdealSheafData.ofIdealTop (Ideal.span {a}) with hIdef
  have h1 := Helpers_lem_tsr_res2_chart_boundary_ideal.comap_vanishingIdeal_of_smooth
    (uMap' k sB V u) I.support
    ⟨(uMap' k sB V u).base ⁻¹' (I.support : Set _),
      I.support.isClosed.preimage (uMap' k sB V u).continuous⟩ rfl
  rw [Scheme.IdealSheafData.vanishingIdeal_support, hI, hIdef,
    Helpers_lem_tsr_res2_chart_boundary_ideal.comap_ofIdealTop_span] at h1
  have h2 := congrArg (fun J : V.toScheme.IdealSheafData => J.ideal ⟨⊤, isAffineOpen_top _⟩) h1
  simp only at h2
  rw [ofIdealTop_ideal_top, Scheme.IdealSheafData.vanishingIdeal_ideal] at h2
  have h4 : (Ideal.span {(uMap' k sB V u).appTop a}).IsRadical := by
    rw [h2]; exact PrimeSpectrum.isRadical_vanishingIdeal _
  have h5 : (uMap' k sB V u).appTop a = V.topIso.inv (u j) := uMap'_appTop_coord sB V u j
  rw [h5] at h4
  exact h4

/-- Factorisation in a noetherian domain: an element all of whose height-one primes lie over
the prime elements `v_j` is a unit times a monomial in the `v_j`. -/
private theorem exists_unit_mul_prod_pow_aux {A : Type*} [CommRing A] [IsDomain A]
    [IsNoetherianRing A] {ι : Type*} [Fintype ι] [DecidableEq ι] (v : ι → A)
    (hv : ∀ j, Prime (v j)) (f : A) (hf : ∀ P : Ideal A, P.IsPrime → f ∈ P → ∃ j, v j ∈ P) :
    ∃ (ε : Aˣ) (a : ι → ℕ), f = ε * ∏ j, v j ^ a j := by
  have hf0 : f ≠ 0 := by
    rintro rfl
    obtain ⟨j, hj⟩ := hf ⊥ Ideal.isPrime_bot (Submodule.zero_mem _)
    exact (hv j).ne_zero hj
  have key : ∀ f : A, f ≠ 0 → ∃ (g : A) (a : ι → ℕ), f = g * ∏ j, v j ^ a j ∧ ∀ j, ¬ v j ∣ g := by
    intro f
    induction f using (wellFounded_dvdNotUnit (α := A)).induction with
    | _ f ih =>
      intro hf0
      by_cases h : ∃ j, v j ∣ f
      · obtain ⟨j, f', rfl⟩ := h
        have hf' : f' ≠ 0 := right_ne_zero_of_mul hf0
        obtain ⟨g, a, hg, hga⟩ := ih f' ⟨hf', v j, (hv j).not_unit, mul_comm _ _⟩ hf'
        refine ⟨g, (a + Pi.single j 1 : ι → ℕ), ?_, hga⟩
        rw [hg]
        have : ∏ i, v i ^ (a + Pi.single j 1 : ι → ℕ) i = (∏ i, v i ^ a i) * v j := by
          simp only [Pi.add_apply, pow_add]
          rw [Finset.prod_mul_distrib]
          congr 1
          rw [Finset.prod_eq_single j]
          · simp
          · intro i _ hij; simp [Pi.single_apply, hij]
          · simp
        rw [this]; ring
      · push Not at h
        exact ⟨f, 0, by simp, h⟩
  obtain ⟨g, a, hg, hga⟩ := key f hf0
  have hg0 : g ≠ 0 := by rintro rfl; simp at hg; exact hf0 hg
  have hgu : IsUnit g := by
    by_contra hgn
    have hne : Ideal.span {g} ≠ ⊤ := by
      rwa [Ne, Ideal.span_singleton_eq_top]
    obtain ⟨M, hM, hgM⟩ := Ideal.exists_le_maximal _ hne
    obtain ⟨P, hP, hPM⟩ := Ideal.exists_minimalPrimes_le (J := M) hgM
    haveI : P.IsPrime := hP.1.1
    have hgP : g ∈ P := hP.1.2 (Ideal.mem_span_singleton_self g)
    have hfP : f ∈ P := by rw [hg]; exact Ideal.mul_mem_right _ _ hgP
    obtain ⟨j, hj⟩ := hf P ‹_› hfP
    have hh : P.height ≤ 1 := Ideal.height_le_one_of_isPrincipal_of_mem_minimalPrimes _ P hP
    have hQ : (Ideal.span {v j}).IsPrime := (Ideal.span_singleton_prime (hv j).ne_zero).2 (hv j)
    have hle : Ideal.span {v j} ≤ P := (Ideal.span_singleton_le_iff_mem _).2 hj
    have hQP : Ideal.span {v j} = P := by
      by_contra hne'
      have hlt : Ideal.span {v j} < P := lt_of_le_of_ne hle hne'
      have h1 := Ideal.height_strict_mono_of_isPrime hlt
      have h0 : (Ideal.span {v j}).height ≠ 0 := by
        intro h0
        rw [Ideal.height_eq_zero_iff, IsDomain.minimalPrimes_eq_singleton_bot] at h0
        have : Ideal.span {v j} = ⊥ := h0
        exact (hv j).ne_zero (by simpa using this)
      have : 1 ≤ (Ideal.span {v j}).height := ENat.one_le_iff_ne_zero.2 h0
      exact absurd (lt_of_le_of_lt this h1) (not_lt.2 hh)
    apply hga j
    rw [← Ideal.mem_span_singleton, hQP]; exact hgP
  exact ⟨hgu.unit, a, hg⟩

/-- A point of the spectrum of the sections over an affine open lies over the basic open of `f`
exactly when `f` is not in the prime. -/
private theorem fromSpec_mem_basicOpen_iff {X : Scheme.{u}} {U : X.Opens} (hU : IsAffineOpen U)
    (f : Γ(X, U)) (P : PrimeSpectrum Γ(X, U)) :
    hU.fromSpec P ∈ X.basicOpen f ↔ f ∉ P.asIdeal := by
  have h := congrArg (fun W : (Spec Γ(X, U)).Opens => P ∈ W) (hU.fromSpec_preimage_basicOpen f)
  simp only [eq_iff_iff] at h
  exact h.trans (PrimeSpectrum.mem_basicOpen f P)

/-- The generic point of an irreducible scheme has coheight zero. -/
private theorem coheight_genericPoint_eq_zero' (Y : Scheme.{u}) [IrreducibleSpace Y] :
    Order.coheight (genericPoint Y) = 0 :=
  Order.coheight_eq_zero.2 fun b _ =>
    Scheme.le_iff_specializes.2 (_root_.genericPoint_specializes b)

/-- A radical principal ideal transfers along a ring isomorphism. -/
private theorem isRadical_span_of_ringEquiv {R S : Type*} [CommRing R] [CommRing S] (e : R ≃+* S)
    (a : R) (h : (Ideal.span {a}).IsRadical) : (Ideal.span {e a}).IsRadical := by
  intro x hx
  obtain ⟨n, hn⟩ := hx
  rw [Ideal.mem_span_singleton] at hn ⊢
  have h1 : a ∣ (e.symm x) ^ n := by
    have := map_dvd e.symm.toRingHom hn
    simpa using this
  have h2 : (e.symm x) ∈ Ideal.span {a} := h ⟨n, by rwa [Ideal.mem_span_singleton]⟩
  rw [Ideal.mem_span_singleton] at h2
  simpa using map_dvd e.toRingHom h2

/-- **Coordinates of a base chart cutting out a prime divisor are prime elements.** -/
private theorem IsBaseChart.prime_of_support {k : Type u} [Field k] {B : Scheme.{u}} [IsIntegral B]
    {sB : B ⟶ Spec (.of k)} {D : Mori.Divisor B} {b : B} {V : B.Opens} {r : ℕ}
    {u : Fin r → Γ(B, V)} (hc : IsBaseChart sB D b V u) (hV : IsAffineOpen V) (j : Fin r)
    (E : Mori.PrimeDivisor B)
    (hE : ∀ x ∈ V, x ∉ B.basicOpen (u j) ↔ x ∈ (E.support : Set B))
    (hbE : b ∈ (E.support : Set B)) : Prime (u j) := by
  haveI : Nonempty V := ⟨⟨b, hc.mem⟩⟩
  haveI : IsDomain Γ(B, V) := IsIntegral.component_integral V
  have hne : u j ≠ 0 := by
    intro h0
    have hη : genericPoint B ∈ V := by
      show genericPoint B ∈ (V : Set B)
      rw [(genericPoint_spec B).mem_open_set_iff V.isOpen]
      exact ⟨b, trivial, hc.mem⟩
    have h1 : genericPoint B ∈ (E.support : Set B) := by
      refine (hE _ hη).1 ?_
      rw [h0, Scheme.basicOpen_zero]
      exact id
    rw [AlgebraicGeometry.PrimeDivisor.support_eq_closure, ← specializes_iff_mem_closure] at h1
    have h2 : E.genericPoint = genericPoint B := (h1.antisymm (_root_.genericPoint_specializes _)).eq
    have h3 := E.coheight_genericPoint
    rw [h2, coheight_genericPoint_eq_zero'] at h3
    exact zero_ne_one h3
  have hrad : (Ideal.span {u j}).IsRadical := by
    have h := isRadical_span_of_ringEquiv V.topIso.commRingCatIsoToRingEquiv
      (V.topIso.inv.hom (u j)) (hc.isRadical_span hV j)
    have e : V.topIso.commRingCatIsoToRingEquiv (V.topIso.inv.hom (u j)) = u j :=
      Iso.inv_hom_id_apply V.topIso (u j)
    rwa [e] at h
  have hS : IsIrreducible (E.support : Set B) := by
    rw [AlgebraicGeometry.PrimeDivisor.support_eq_closure]; exact isIrreducible_singleton.closure
  have hset : PrimeSpectrum.zeroLocus ((Ideal.span {u j} : Ideal Γ(B, V)) : Set Γ(B, V)) =
      hV.fromSpec ⁻¹' (E.support : Set B) := by
    ext P
    rw [PrimeSpectrum.zeroLocus_span, PrimeSpectrum.mem_zeroLocus, Set.singleton_subset_iff]
    have hPV : hV.fromSpec P ∈ V := by
      have := Set.mem_range_self (f := hV.fromSpec) P
      rw [hV.range_fromSpec] at this
      exact this
    change u j ∈ P.asIdeal ↔ hV.fromSpec P ∈ (E.support : Set B)
    rw [← hE _ hPV, fromSpec_mem_basicOpen_iff hV (u j) P, not_not]
  have hirr : IsIrreducible (PrimeSpectrum.zeroLocus
      ((Ideal.span {u j} : Ideal Γ(B, V)) : Set Γ(B, V))) := by
    rw [hset]
    refine ⟨⟨hV.primeIdealOf ⟨b, hc.mem⟩, ?_⟩, hS.isPreirreducible.preimage
      hV.fromSpec.isOpenEmbedding⟩
    change hV.fromSpec _ ∈ (E.support : Set B)
    rw [hV.fromSpec_primeIdealOf]; exact hbE
  exact (Ideal.span_singleton_prime hne).1
    ((PrimeSpectrum.isIrreducible_zeroLocus_iff_of_radical _ hrad).1 hirr)

private theorem isIrreducible_of_isOpen_of_nonempty {X : Type*} [TopologicalSpace X]
    [IrreducibleSpace X] {U : Set X} (hU : IsOpen U) (hne : U.Nonempty) : IsIrreducible U := by
  refine ⟨hne, fun u v hu hv ⟨x, hxs, hxu⟩ ⟨y, hys, hyv⟩ => ?_⟩
  obtain ⟨z, -, ⟨hzU, hzu⟩, ⟨-, hzv⟩⟩ := (IrreducibleSpace.isIrreducible_univ X).2 (U ∩ u) (U ∩ v)
    (hU.inter hu) (hU.inter hv) ⟨x, trivial, hxs, hxu⟩ ⟨y, trivial, hys, hyv⟩
  exact ⟨z, hzU, hzu, hzv⟩

/-- **The base of a base change chart.** Let `β : (B'', D'') ⟶ (B, D_B)` be a base modification,
`b'' ∈ B''` and `(V, u_1, …, u_r)` a base chart at `β(b'')`. Then there are a base chart
`(V'', v_1, …, v_{r''})` at `b''` with `V''` affine and irreducible, `V'' ⊆ β⁻¹(V)` and
`v_j(b'') = 0` for all `j`, exponents `a_{ij} ∈ ℕ` and units `ε_i ∈ 𝒪(V'')^×` with
`β^* u_i |_{V''} = ε_i ∏_j v_j^{a_{ij}}`. -/
@[mmp "lem_tzn1_base_change_chart_base_units"]
public theorem IsBaseModification.exists_isBaseChart_map_eq_unit_mul_prod_pow {k : Type u}
    [Field k] [PerfectField k] {B B'' : Scheme.{u}} {sB : B ⟶ Spec (.of k)}
    {sB'' : B'' ⟶ Spec (.of k)} {DB : Mori.Divisor B} {D'' : Mori.Divisor B''} {β : B'' ⟶ B}
    (hβ : IsBaseModification sB sB'' DB D'' β) (b'' : B'') {V : B.Opens} {r : ℕ}
    {u : Fin r → Γ(B, V)} (hu : IsBaseChart sB DB (β.base b'') V u) :
    ∃ (V'' : B''.Opens) (r'' : ℕ) (v : Fin r'' → Γ(B'', V'')) (hV : V'' ≤ β ⁻¹ᵁ V)
      (a : Fin r → Fin r'' → ℕ) (ε : Fin r → (Γ(B'', V''))ˣ),
      IsBaseChart sB'' D'' b'' V'' v ∧ IsAffineOpen V'' ∧ IsIrreducible (V'' : Set B'') ∧
      (∀ j, b'' ∉ B''.basicOpen (v j)) ∧
      ∀ i, B''.presheaf.map (homOfLE hV).op (β.app V (u i)) =
        ↑(ε i) * ∏ j, v j ^ a i j := by
  classical
  haveI hvar : AlgebraicGeometry.IsVariety k sB'' := hβ.isSNCBase_source.isVariety
  haveI : IsLocallyNoetherian B'' := LocallyOfFiniteType.isLocallyNoetherian sB''
  obtain ⟨V₁, r'', v₁, e, hc₁, hz₁⟩ := exists_isBaseChart hβ.isSNCBase_source b''
  have hb₁ : b'' ∈ V₁ := hc₁.mem
  have hbV : b'' ∈ β ⁻¹ᵁ V := hu.mem
  obtain ⟨V'', hV''aff, hb'', hV''le⟩ := TopologicalSpace.Opens.isBasis_iff_nbhd.1
    B''.isBasis_affineOpens (show b'' ∈ V₁ ⊓ β ⁻¹ᵁ V from ⟨hb₁, hbV⟩)
  have hV₁ : V'' ≤ V₁ := hV''le.trans inf_le_left
  have hV : V'' ≤ β ⁻¹ᵁ V := hV''le.trans inf_le_right
  let v : Fin r'' → Γ(B'', V'') := fun j => B''.presheaf.map (homOfLE hV₁).op (v₁ j)
  have hc : IsBaseChart sB'' D'' b'' V'' v := hc₁.restrict hV₁ hb''
  have hE : ∀ j, ∀ x ∈ V'', x ∉ B''.basicOpen (v j) ↔ x ∈ ((e j).1.support : Set B'') := by
    intro j x hx
    have h1 := Set.ext_iff.1 (hz₁ j) x
    have hx1 : x ∈ (V₁ : Set B'') := hV₁ hx
    have h2 : x ∈ B''.zeroLocus {v₁ j} ↔ x ∉ B''.basicOpen (v₁ j) := by
      rw [Scheme.mem_zeroLocus_iff]
      simp only [Set.mem_singleton_iff, forall_eq]
    have h3 : x ∉ B''.basicOpen (v j) ↔ x ∉ B''.basicOpen (v₁ j) := by
      show x ∉ B''.basicOpen (B''.presheaf.map (homOfLE hV₁).op (v₁ j)) ↔ _
      rw [Scheme.basicOpen_res]
      exact ⟨fun h h' => h ⟨hx, h'⟩, fun h h' => h h'.2⟩
    rw [h3, ← h2]
    exact ⟨fun h => (h1.1 ⟨h, hx1⟩).1, fun h => (h1.2 ⟨h, hx1⟩).1⟩
  have hprime : ∀ j, Prime (v j) := fun j =>
    hc.prime_of_support hV''aff j (e j).1 (hE j) (e j).2.2
  haveI : Nonempty V'' := ⟨⟨b'', hb''⟩⟩
  haveI : IsDomain Γ(B'', V'') := IsIntegral.component_integral V''
  haveI : IsNoetherianRing Γ(B'', V'') :=
    IsLocallyNoetherian.component_noetherian ⟨V'', hV''aff⟩
  have hf : ∀ i, ∀ P : Ideal Γ(B'', V''), P.IsPrime →
      B''.presheaf.map (homOfLE hV).op (β.app V (u i)) ∈ P → ∃ j, v j ∈ P := by
    intro i P hP hfP
    let P' : PrimeSpectrum Γ(B'', V'') := ⟨P, hP⟩
    have hxV : hV''aff.fromSpec P' ∈ V'' := by
      have := Set.mem_range_self (f := hV''aff.fromSpec) P'
      rw [hV''aff.range_fromSpec] at this
      exact this
    set x := hV''aff.fromSpec P' with hx
    have h1 : x ∉ B''.basicOpen (B''.presheaf.map (homOfLE hV).op (β.app V (u i))) :=
      fun h => (fromSpec_mem_basicOpen_iff hV''aff _ P').1 h hfP
    have h2 : x ∉ B''.basicOpen (β.app V (u i)) := fun h => h1 (by
      rw [Scheme.basicOpen_res]; exact ⟨hxV, h⟩)
    have h3 : β.base x ∉ B.basicOpen (u i) := fun h => h2 (by
      rw [← Scheme.preimage_basicOpen]; exact h)
    have hβx : β.base x ∈ V := hV hxV
    have h4 : β.base x ∈ (DB.supp : Set B) := (hu.mem_supp_iff hβx).2 ⟨i, h3⟩
    have h5 : x ∈ (D''.supp : Set B'') := hβ.preimage_supp_subset h4
    obtain ⟨j, hj⟩ := (hc.mem_supp_iff hxV).1 h5
    refine ⟨j, ?_⟩
    by_contra hvj
    exact hj ((fromSpec_mem_basicOpen_iff hV''aff (v j) P').2 hvj)
  have hex : ∀ i, ∃ (ε : (Γ(B'', V''))ˣ) (a : Fin r'' → ℕ),
      B''.presheaf.map (homOfLE hV).op (β.app V (u i)) = ↑ε * ∏ j, v j ^ a j := fun i =>
    exists_unit_mul_prod_pow_aux v hprime _ (hf i)
  choose ε a h using hex
  refine ⟨V'', r'', v, hV, a, ε, hc, hV''aff, ?_, ?_, h⟩
  · exact isIrreducible_of_isOpen_of_nonempty V''.isOpen ⟨b'', hb''⟩
  · intro j hj
    exact (hE j b'' hb'').2 (e j).2.2 hj

end MMP
