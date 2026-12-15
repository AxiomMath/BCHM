module
public import Mathlib
public import MMP.Attr
public import MMP.AlgebraicGeometry.Toroidal.LogSmooth.Defs
public import MMP.AlgebraicGeometry.Toroidal.MonomialIdeal.Defs
public import MMP.RingTheory.DiscreteValuationRing.NormalDomainHeightOneIntersection
public import MMP.RingTheory.DiscreteValuationRing.HeightOneLocalization
public import MMP.AlgebraicGeometry.Toroidal.MonomialIdeal.DerivationStableCriterion
public import MMP.AlgebraicGeometry.Toroidal.LogSmooth.Normal
public import MMP.AlgebraicGeometry.Toroidal.LogSmooth.BoundaryCodimOne
public import MMP.AlgebraicGeometry.Toroidal.LogSmooth.StrictSmoothPullback
public import MMP.AlgebraicGeometry.Resolution.MonomialIdealSNC
public import MMP.AlgebraicGeometry.Resolution.MaximalContact.Derivative
import all MMP.AlgebraicGeometry.Toroidal.MonomialIdeal.ChartStalkDerivationStable

/-!
# Functions invertible off the boundary generate monomial ideals

Let `(W, D_W, f)` be a log smooth `B`-scheme (`IsLogSmoothOver`) over a base `(B, D_B)` lying
over an algebraically closed field `k` of characteristic zero, let `O ⊆ W` be open and let
`g ∈ 𝒪(O)` be invertible on `O ∖ D_W`. Then the principal ideal `g 𝒪_O` is a monomial ideal of
the restricted log smooth scheme `(O, D_W|_O, f|_O)`.

On the normal scheme `O`, the boundary has codimension one and `O ∖ D_W` is dense; at a height
one prime the local ring is a discrete valuation ring, and a function which is a unit off `D_W`
is, at each such prime, a power of a uniformiser times a unit. Logarithmic derivations along the
boundary then send `g` into `g 𝒪_O`, and by Hartogs' property this holds everywhere, so the
monomial criterion applies.

## Main results

* `IsLogSmoothOver.isMonomialIdeal_span_singleton`: if `g ∈ Γ(W, O)` is invertible on
  `O ∖ D_W`, then `g 𝒪_O` is a monomial ideal of `(O, D_W|_O, f|_O)`.

## Implementation notes

* The restriction of `(W, D_W, f)` to the open `O` is `(O, D_W.comap O.ι, O.ι ≫ f)`, where
  `O.ι : O ⟶ W` is the open immersion; the ideal sheaf `g 𝒪_O` is
  `Scheme.IdealSheafData.ofIdealTop (Ideal.span {g})`, with `g` transported to a global section
  of `O` along `O.topIso`.
* "`g` is invertible on `O ∖ D_W`" is the inclusion `O ∖ Supp D_W ⊆ D(g)` of underlying sets,
  where `D(g) = W.basicOpen g` is the locus where `g` is a unit.
* The complex numbers `ℂ` of [Abramovich–Temkin–Włodarczyk] are replaced by an algebraically
  closed field of characteristic zero, the setting of the monomial criterion
  `IsLogSmoothOver.isMonomialIdeal_iff`.

## References

* [D. Abramovich, M. Temkin, J. Włodarczyk, *Relative desingularization and principalization of
  ideals*, arXiv:2003.03659]
-/

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry TopologicalSpace

universe u

namespace MMP

/-! ### Algebra: Hartogs and logarithmic derivations -/

/-- An element `b ≠ 0` of a noetherian normal domain divides `a` as soon as the quotient `a / b`
is integral at every height one prime. -/
private theorem dvd_of_forall_height_one_aux {R : Type*} [CommRing R] [IsDomain R]
    [IsNoetherianRing R] [IsIntegrallyClosed R] {a b : R} (hb : b ≠ 0)
    (h : ∀ p : Ideal R, p.IsPrime → p.height = 1 → ∃ c d : R, d ∉ p ∧ d * a = c * b) :
    b ∣ a := by
  have key : ∀ (K : Type _) [Field K] [Algebra R K] [IsFractionRing R K], b ∣ a := by
    intro K _ _ _
    have hb' : algebraMap R K b ≠ 0 := (map_ne_zero_iff _ (IsFractionRing.injective R K)).2 hb
    have hmem : algebraMap R K a / algebraMap R K b ∈
        (⨅ 𝔭 : PrimeSpectrum R, ⨅ _ : 𝔭.asIdeal.height = 1,
          Localization.subalgebra.ofField K _ 𝔭.asIdeal.primeCompl_le_nonZeroDivisors) := by
      simp only [Algebra.mem_iInf]
      intro 𝔭 h1
      obtain ⟨c, d, hd, hdc⟩ := h 𝔭.asIdeal 𝔭.isPrime h1
      have hd' : algebraMap R K d ≠ 0 := by
        refine (map_ne_zero_iff _ (IsFractionRing.injective R K)).2 ?_
        rintro rfl
        exact hd (zero_mem _)
      show ∃ a' s, ∃ _ : s ∈ 𝔭.asIdeal.primeCompl, _ = algebraMap R K a' * (algebraMap R K s)⁻¹
      refine ⟨c, d, hd, ?_⟩
      have := congrArg (algebraMap R K) hdc
      simp only [map_mul] at this
      field_simp
      linear_combination this
    rw [MMP.iInf_localization_height_eq_one_eq_bot K] at hmem
    obtain ⟨r, hr⟩ := Algebra.mem_bot.1 hmem
    refine ⟨r, ?_⟩
    apply IsFractionRing.injective R K
    rw [map_mul, hr]
    field_simp
  exact key (FractionRing R)

/-- In a discrete valuation ring over a field of characteristic zero, a derivation preserving a
nonzero proper ideal sends every element `s` into `s 𝒪`. -/
private theorem dvd_derivation_of_dvr_aux {k S : Type*} [Field k] [CharZero k] [CommRing S]
    [IsDomain S] [IsDiscreteValuationRing S] [Algebra k S] (δ : Derivation k S S) (D : Ideal S)
    (hD0 : D ≠ ⊥) (hDm : D ≤ IsLocalRing.maximalIdeal S) (hδ : ∀ d ∈ D, δ d ∈ D) (s : S) :
    s ∣ δ s := by
  obtain ⟨π, hπ⟩ := IsDiscreteValuationRing.exists_irreducible S
  obtain ⟨n, hn⟩ := IsDiscreteValuationRing.ideal_eq_span_pow_irreducible hD0 hπ
  have hn0 : n ≠ 0 := by
    rintro rfl
    apply (IsLocalRing.maximalIdeal.isMaximal S).ne_top
    rw [eq_top_iff]
    refine le_trans ?_ hDm
    rw [hn]; simp
  obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hn0
  have hmem : π ^ (m + 1) ∈ D := by rw [hn]; exact Ideal.mem_span_singleton_self _
  have h1 := hδ _ hmem
  rw [hn, Ideal.mem_span_singleton, Derivation.leibniz_pow] at h1
  have hu : IsUnit ((m + 1 : ℕ) : S) := by
    have : IsUnit ((m + 1 : ℕ) : k) := (Nat.cast_ne_zero.2 (Nat.succ_ne_zero m)).isUnit
    simpa using this.map (algebraMap k S)
  have hπ0 : π ≠ 0 := hπ.ne_zero
  have h2 : π ∣ δ π := by
    simp only [Nat.add_sub_cancel, smul_eq_mul, nsmul_eq_mul] at h1
    have h3 : π ^ m * π ∣ π ^ m * (((m + 1 : ℕ) : S) * δ π) := by
      rw [← pow_succ]; convert h1 using 1; ring
    rw [mul_dvd_mul_iff_left (pow_ne_zero m hπ0)] at h3
    exact (hu.dvd_mul_left).1 h3
  by_cases hs : s = 0
  · subst hs; simp
  obtain ⟨e, v, rfl⟩ := IsDiscreteValuationRing.eq_unit_mul_pow_irreducible hs hπ
  have h4 : π ^ e ∣ δ (↑v * π ^ e) := by
    rcases Nat.eq_zero_or_pos e with rfl | he
    · simp
    obtain ⟨e', rfl⟩ := Nat.exists_eq_succ_of_ne_zero he.ne'
    rw [Derivation.leibniz, Derivation.leibniz_pow]
    simp only [smul_eq_mul, nsmul_eq_mul, Nat.succ_sub_one]
    obtain ⟨w, hw⟩ := h2
    refine dvd_add ⟨↑v * (e'.succ : S) * w, ?_⟩ ⟨δ ↑v, by ring⟩
    rw [hw]; simp only [Nat.succ_eq_add_one]; ring
  obtain ⟨t, ht⟩ := h4
  refine ⟨↑v⁻¹ * t, ?_⟩
  rw [ht]
  have : (↑v * ↑v⁻¹ : S) = 1 := v.mul_inv
  linear_combination (-(π ^ e * t)) * this

/-- A derivation compatible with an algebra map `R → A` preserves the extension of an ideal of `R`
that is preserved by the derivation on `R`. -/
private theorem derivation_mem_map_aux {k R A : Type*} [CommRing k] [CommRing R] [CommRing A]
    [Algebra k R] [Algebra k A] [Algebra R A] (δ : Derivation k R R) (δA : Derivation k A A)
    (hδA : ∀ r, δA (algebraMap R A r) = algebraMap R A (δ r)) (D : Ideal R)
    (hδ : ∀ d ∈ D, δ d ∈ D) : ∀ d ∈ D.map (algebraMap R A), δA d ∈ D.map (algebraMap R A) := by
  intro d hd
  induction hd using Submodule.span_induction with
  | mem x hx =>
    obtain ⟨y, hy, rfl⟩ := hx
    rw [hδA]
    exact Ideal.mem_map_of_mem _ (hδ y hy)
  | zero => simp
  | add x y _ _ hx hy => rw [map_add]; exact Ideal.add_mem _ hx hy
  | smul c x hxm hx =>
    rw [smul_eq_mul, Derivation.leibniz, smul_eq_mul, smul_eq_mul]
    exact Ideal.add_mem _ (Ideal.mul_mem_left _ _ hx) (Ideal.mul_mem_right _ _ hxm)

/-- If `a` becomes divisible by `s` in a localization at a prime `P`, then the colon ideal
`(s) : a` is not contained in `P`. -/
private theorem not_colon_le_of_map_dvd {R A : Type*} [CommRing R] [CommRing A] [Algebra R A]
    (P : Ideal R) [hP : P.IsPrime] [IsLocalization.AtPrime A P] {s a : R}
    (h : algebraMap R A s ∣ algebraMap R A a) : ¬ (Ideal.span {s}).colon {a} ≤ P := by
  intro hJP
  obtain ⟨r, hr⟩ := h
  obtain ⟨⟨c, t⟩, hct⟩ := IsLocalization.surj (S := A) P.primeCompl r
  simp only at hct
  have h1 : algebraMap R A (t * a) = algebraMap R A (s * c) := by
    simp only [map_mul]
    rw [hr]
    linear_combination (algebraMap R A s) * hct
  obtain ⟨u, hu⟩ := IsLocalization.exists_of_eq (M := P.primeCompl) h1
  have hmemJ : (u : R) * t ∈ (Ideal.span {s}).colon {a} := by
    rw [Submodule.mem_colon_singleton, smul_eq_mul, Ideal.mem_span_singleton]
    exact ⟨u * c, by linear_combination hu⟩
  exact (hP.mem_or_mem (hJP hmemJ)).elim (fun h => u.2 h) (fun h => t.2 h)

/-- **Hartogs for logarithmic derivations.** Let `R` be a noetherian normal domain over a field of
characteristic zero, `δ` a derivation preserving a nonzero ideal `D`, and `s ∈ R` such that `D`
lies in every height one prime containing `s`. Then `s` divides `δ s`. -/
private theorem dvd_derivation_of_height_one_aux {k R : Type*} [Field k] [CharZero k] [CommRing R]
    [IsDomain R] [IsNoetherianRing R] [IsIntegrallyClosed R] [Algebra k R]
    (δ : Derivation k R R) (D : Ideal R) (hD0 : D ≠ ⊥) (hδ : ∀ d ∈ D, δ d ∈ D) (s : R)
    (hs : ∀ p : Ideal R, p.IsPrime → p.height = 1 → s ∈ p → D ≤ p) : s ∣ δ s := by
  by_cases hs0 : s = 0
  · subst hs0; simp
  refine dvd_of_forall_height_one_aux hs0 fun p hp hp1 => ?_
  by_cases hsp : s ∈ p
  · have hDp := hs p hp hp1 hsp
    haveI : IsDiscreteValuationRing (Localization.AtPrime p) :=
      MMP.IsLocalization.AtPrime.isDiscreteValuationRing_of_height_eq_one p hp1 _
    obtain ⟨δS, hδS⟩ := MMP.Resolution.exists_derivation_extend_of_isLocalization (k := k)
      (R := R) (A := Localization.AtPrime p) p.primeCompl δ
    have hinj : Function.Injective (algebraMap R (Localization.AtPrime p)) :=
      IsLocalization.injective _ p.primeCompl_le_nonZeroDivisors
    have hD0S : D.map (algebraMap R (Localization.AtPrime p)) ≠ ⊥ := by
      obtain ⟨d, hd, hd0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hD0
      intro h
      have : algebraMap R (Localization.AtPrime p) d ∈
          D.map (algebraMap R (Localization.AtPrime p)) :=
        Ideal.mem_map_of_mem _ hd
      rw [h, Ideal.mem_bot] at this
      exact hd0 (hinj (by rw [this, map_zero]))
    have hDm : D.map (algebraMap R (Localization.AtPrime p)) ≤
        IsLocalRing.maximalIdeal (Localization.AtPrime p) := by
      have := IsLocalization.AtPrime.comap_maximalIdeal (Localization.AtPrime p) p
      rw [Ideal.map_le_iff_le_comap]
      exact hDp.trans this.ge
    obtain ⟨w, hw⟩ := dvd_derivation_of_dvr_aux (k := k) (S := Localization.AtPrime p) δS _ hD0S
      hDm (derivation_mem_map_aux δ δS hδS D hδ) (algebraMap R (Localization.AtPrime p) s)
    obtain ⟨⟨c, d⟩, hcd⟩ := IsLocalization.surj (S := Localization.AtPrime p) p.primeCompl w
    refine ⟨c, d, d.2, hinj ?_⟩
    simp only [map_mul]
    rw [← hδS, hw]
    simp only at hcd
    linear_combination (algebraMap R (Localization.AtPrime p) s) * hcd
  · exact ⟨δ s, s, hsp, by ring⟩

/-! ### Stalks of a log smooth scheme -/

/-- The local rings of a log smooth scheme are noetherian. -/
private theorem isNoetherianRing_stalk_aux {k : Type u} [Field k] {B W : Scheme.{u}}
    {sB : B ⟶ Spec (.of k)} {DB : Mori.Divisor B} {f : W ⟶ B} {DW : W.IdealSheafData}
    (h : IsLogSmoothOver sB DB f DW) (w : W) : IsNoetherianRing (W.presheaf.stalk w) := by
  obtain ⟨c⟩ := h.nonempty_toroidalChartOverBase w
  haveI := c.etale_φ
  haveI hlft : LocallyOfFiniteType ((c.φ ≫ f) ≫ sB) := c.locallyOfFiniteType_comp_comp
  haveI : IsLocallyNoetherian c.U := LocallyOfFiniteType.isLocallyNoetherian ((c.φ ≫ f) ≫ sB)
  obtain ⟨x, hx⟩ := c.mem_range
  have key : IsNoetherianRing (W.presheaf.stalk (c.φ x)) := by
    algebraize [(c.φ.stalkMap x).hom]
    have hloc : IsLocalHom (algebraMap (W.presheaf.stalk (c.φ x)) (c.U.presheaf.stalk x)) :=
      inferInstanceAs (IsLocalHom (c.φ.stalkMap x).hom)
    have hflat : Module.Flat (W.presheaf.stalk (c.φ x)) (c.U.presheaf.stalk x) := by
      rw [← RingHom.flat_algebraMap_iff, RingHom.algebraMap_toAlgebra]
      exact Flat.stalkMap c.φ x
    have hff : Module.FaithfullyFlat (W.presheaf.stalk (c.φ x)) (c.U.presheaf.stalk x) :=
      Module.FaithfullyFlat.of_flat_of_isLocalHom
    exact (isNoetherianRing_iff_ideal_fg _).2 fun I =>
      Ideal.FG.of_FG_map_of_faithfullyFlat (IsNoetherian.noetherian
        (Ideal.map (algebraMap (W.presheaf.stalk (c.φ x)) (c.U.presheaf.stalk x)) I))
  rwa [hx] at key

section Stalk

variable {k : Type u} [Field k] {B X : Scheme.{u}} {sB : B ⟶ Spec (.of k)}
  {DB : Mori.Divisor B} {f : X ⟶ B} {DX : X.IdealSheafData}

/-- The stalk of the boundary of a log smooth scheme at any point is a nonzero ideal. -/
private theorem stalk_ne_bot_aux (hX : IsLogSmoothOver sB DB f DX) (x : X) :
    IdealSheafData.stalk DX x ≠ ⊥ := by
  intro h0
  haveI := hX.isNormal.stalk_isDomain x
  let q : PrimeSpectrum (X.presheaf.stalk x) := ⟨⊥, Ideal.isPrime_bot⟩
  have hsp : X.fromSpecStalk x q ⤳ x := Intersection.fromSpecStalk_specializes x q
  have hpr : Intersection.primeOfSpecializes hsp = ⊥ :=
    Intersection.comap_maximalIdeal_stalkSpecializes_fromSpecStalk x q
  have hmem : X.fromSpecStalk x q ∈ DX.support :=
    (Resolution.mem_support_iff_stalk_le_primeOfSpecializes DX hsp).2 (by rw [h0]; exact bot_le)
  generalize X.fromSpecStalk x q = y' at hsp hpr hmem
  haveI := hX.isNormal.stalk_isDomain y'
  have hdim : ringKrullDim (X.presheaf.stalk y') = 0 := by
    letI := (X.presheaf.stalkSpecializes hsp).hom.toAlgebra
    haveI := Intersection.isLocalization_stalkSpecializes hsp
    have hmax := IsLocalization.AtPrime.map_eq_maximalIdeal
      (Intersection.primeOfSpecializes hsp) (X.presheaf.stalk y')
    rw [hpr, Ideal.map_bot] at hmax
    rw [← IsLocalRing.maximalIdeal_height_eq_ringKrullDim, ← hmax, Ideal.height_bot]
    rfl
  have hcoh : Order.coheight y' = 0 := by
    rw [ringKrullDim_stalk_eq_coheight] at hdim
    exact_mod_cast hdim
  set e := irreducibleSetEquivPoints (α := X)
  have hZ : Order.coheight (e.symm y') = 0 := by
    rw [Order.coheight_orderIso e.symm y', hcoh]
  have hZsub : ((e.symm y' : IrreducibleCloseds X) : Set X) ⊆ DX.support := by
    have : ((e.symm y' : IrreducibleCloseds X) : Set X) = closure {y'} := rfl
    rw [this]
    exact closure_minimal (Set.singleton_subset_iff.2 hmem) DX.support.isClosed
  have hmax : Maximal (fun Y : IrreducibleCloseds X ↦ (Y : Set X) ⊆ DX.support) (e.symm y') :=
    ⟨hZsub, fun Y _ hle => (Order.coheight_eq_zero.1 hZ) hle⟩
  have h1 := hX.coheight_eq_one_of_maximal_subset_support _ hmax
  rw [hZ] at h1
  exact zero_ne_one h1

/-- If a section `s` is a unit off the boundary, the stalk of the boundary at `x` lies in every
prime of `𝒪_{X,x}` containing the germ of `s`. -/
private theorem stalk_le_of_germ_mem_aux {x : X} {V : X.Opens} (hxV : x ∈ V) (s : Γ(X, V))
    (hs : ∀ (y : X) (hy : y ∈ V), y ∉ DX.support → IsUnit (X.presheaf.germ V y hy s))
    (p : Ideal (X.presheaf.stalk x)) [hp : p.IsPrime]
    (hsp : X.presheaf.germ V x hxV s ∈ p) : IdealSheafData.stalk DX x ≤ p := by
  let q : PrimeSpectrum (X.presheaf.stalk x) := ⟨p, hp⟩
  have hsp' : X.fromSpecStalk x q ⤳ x := Intersection.fromSpecStalk_specializes x q
  have hpr : Intersection.primeOfSpecializes hsp' = p :=
    Intersection.comap_maximalIdeal_stalkSpecializes_fromSpecStalk x q
  rw [← hpr]
  refine (Resolution.mem_support_iff_stalk_le_primeOfSpecializes DX hsp').1 ?_
  by_contra hy
  have hyV : X.fromSpecStalk x q ∈ V := hsp'.mem_open V.isOpen hxV
  have hu := hs _ hyV hy
  rw [← hpr] at hsp
  have h1 : (X.presheaf.stalkSpecializes hsp').hom (X.presheaf.germ V x hxV s) ∈
      IsLocalRing.maximalIdeal _ := hsp
  have hu' : IsUnit ((X.presheaf.stalkSpecializes hsp').hom (X.presheaf.germ V x hxV s)) := by
    have := TopCat.Presheaf.germ_stalkSpecializes_apply X.presheaf hxV hsp' s
    rw [this]; exact hu
  exact (IsLocalRing.mem_maximalIdeal _ |>.1 h1) hu'

/-- **Divisibility of the derivative.** Let `(X, D_X, f)` be a log smooth `B`-scheme over a field
of characteristic zero, `V ⊆ X` an affine open and `s ∈ Γ(X, V)` invertible on `V ∖ D_X`. Then
every `k`-derivation of `Γ(X, V)` preserving the ideal of `D_X` maps `s` into `s Γ(X, V)`. -/
private theorem dvd_derivation_of_isLogSmoothOver_aux [CharZero k]
    (hX : IsLogSmoothOver sB DB f DX) (V : X.affineOpens) (s : Γ(X, V.1))
    (hs : ∀ (y : X) (hy : y ∈ V.1), y ∉ DX.support → IsUnit (X.presheaf.germ V.1 y hy s))
    (δ : letI := Mori.sectionAlgebra (f ≫ sB) V.1; Derivation k Γ(X, V.1) Γ(X, V.1))
    (hδ : letI := Mori.sectionAlgebra (f ≫ sB) V.1; ∀ a ∈ DX.ideal V, δ a ∈ DX.ideal V) :
    s ∣ δ s := by
  letI := Mori.sectionAlgebra (f ≫ sB) V.1
  by_contra hnd
  let J : Ideal Γ(X, V.1) := (Ideal.span {s}).colon {δ s}
  have hJ : J ≠ ⊤ := by
    intro h
    apply hnd
    have h1 : (1 : Γ(X, V.1)) ∈ J := h ▸ Submodule.mem_top
    rwa [Submodule.mem_colon_singleton, one_smul, Ideal.mem_span_singleton] at h1
  obtain ⟨P, hPmax, hJP⟩ := Ideal.exists_le_maximal J hJ
  let P' : PrimeSpectrum Γ(X, V.1) := ⟨P, hPmax.isPrime⟩
  have hmem : V.2.fromSpec P' ∈ V.1 := V.2.range_fromSpec.subset ⟨P', rfl⟩
  set x := V.2.fromSpec P' with hx
  have hprime : V.2.primeIdealOf ⟨x, hmem⟩ = P' := by
    have h1 := V.2.fromSpec_primeIdealOf ⟨x, hmem⟩
    exact V.2.isOpenImmersion_fromSpec.base_open.injective h1
  letI : Algebra Γ(X, V.1) (X.presheaf.stalk x) := (X.presheaf.germ V.1 x hmem).hom.toAlgebra
  haveI hloc : IsLocalization.AtPrime (X.presheaf.stalk x) P := by
    have := V.2.isLocalization_stalk ⟨x, hmem⟩
    rw [hprime] at this
    exact this
  haveI := hX.isNormal.stalk_isDomain x
  haveI := hX.isNormal.stalk_normal x
  haveI := isNoetherianRing_stalk_aux hX x
  letI : Algebra k (X.presheaf.stalk x) :=
    ((algebraMap Γ(X, V.1) (X.presheaf.stalk x)).comp (algebraMap k Γ(X, V.1))).toAlgebra
  haveI : IsScalarTower k Γ(X, V.1) (X.presheaf.stalk x) :=
    IsScalarTower.of_algebraMap_eq fun _ => rfl
  obtain ⟨δR, hδR⟩ := MMP.Resolution.exists_derivation_extend_of_isLocalization (k := k)
    (R := Γ(X, V.1)) (A := X.presheaf.stalk x) P.primeCompl δ
  have hDeq : IdealSheafData.stalk DX x =
      (DX.ideal V).map (algebraMap Γ(X, V.1) (X.presheaf.stalk x)) :=
    IdealSheafData.stalk_eq_map_germ DX x V hmem
  have hδD : ∀ d : X.presheaf.stalk x, d ∈ IdealSheafData.stalk DX x →
      δR d ∈ IdealSheafData.stalk DX x := by
    rw [hDeq]
    exact derivation_mem_map_aux δ δR hδR _ hδ
  have hdvd := dvd_derivation_of_height_one_aux δR (IdealSheafData.stalk DX x)
    (stalk_ne_bot_aux hX x) hδD (algebraMap Γ(X, V.1) (X.presheaf.stalk x) s)
    (fun p hp _ hsp => by
      haveI := hp
      exact stalk_le_of_germ_mem_aux hmem s hs p hsp)
  rw [hδR] at hdvd
  haveI := hPmax.isPrime
  exact not_colon_le_of_map_dvd (A := X.presheaf.stalk x) P hdvd hJP

end Stalk

/-! ### Restriction to an open subscheme -/

/-- If `D` is a reduced closed subscheme and `g` is smooth, then the scheme-theoretic preimage
`g⁻¹(D)` is already reduced, i.e. equal to its radical. -/
private theorem radical_comap_eq_comap_of_smooth_aux {X Y : Scheme.{u}} (I : Y.IdealSheafData)
    [IsReduced I.subscheme] (g : X ⟶ Y) [Smooth g] : (I.comap g).radical = I.comap g := by
  haveI : IsReduced (pullback g I.subschemeι) := isReduced_of_smooth (pullback.snd g I.subschemeι)
  haveI : IsReduced (I.comap g).subscheme := isReduced_of_isOpenImmersion (I.comapIso g).hom
  rw [← Scheme.IdealSheafData.vanishingIdeal_support]
  exact (Scheme.IdealSheafData.eq_vanishingIdeal_of_isReduced_subscheme _ _ rfl).symm

/-- A function on an open `O ⊆ W` which is a unit at `O.ι y` has a unit germ at `y`. -/
private theorem isUnit_germ_topIso_inv_aux {W : Scheme.{u}} (O : W.Opens) (g : Γ(W, O))
    (y : O.toScheme) (hy : O.ι y ∈ W.basicOpen g) :
    IsUnit (O.toScheme.presheaf.germ ⊤ y trivial (O.topIso.inv g)) := by
  have hO : O.ι y ∈ O := y.2
  rw [Scheme.mem_basicOpen W g (O.ι y) hO] at hy
  have h1 := congrArg (fun φ => φ.hom (O.topIso.inv g))
    (Scheme.Opens.germ_stalkIso_hom O y (V := ⊤) trivial)
  simp only [CommRingCat.hom_comp, RingHom.comp_apply] at h1
  have h2 : ∀ h, (W.presheaf.germ (O.ι ''ᵁ ⊤) (O.ι y) h) (O.topIso.inv g) =
      W.presheaf.germ O (O.ι y) hO g := by
    intro h
    rw [Scheme.Opens.topIso_inv]
    exact TopCat.Presheaf.germ_res_apply W.presheaf (eqToHom _) (O.ι y) _ g
  have h4 : (O.stalkIso y).hom.hom (O.toScheme.presheaf.germ ⊤ y trivial (O.topIso.inv g)) =
      W.presheaf.germ O (O.ι y) hO g := h1.trans (h2 _)
  have h3 := hy.map (O.stalkIso y).inv.hom
  rw [← h4] at h3
  have e : ∀ a, (O.stalkIso y).inv.hom ((O.stalkIso y).hom.hom a) = a :=
    fun a => Iso.hom_inv_id_apply _ _
  convert h3 using 1
  exact (e _).symm

/-- Let `(W, D_W, f)` be a log smooth `B`-scheme, `O ⊆ W` open and `g ∈ 𝒪(O)` invertible on
`O ∖ D_W`. Then `g 𝒪_O` is a monomial ideal of `(O, D_W|_O, f|_O)`. -/
@[mmp "lem_tzn1_or_unit_off_boundary"]
public theorem IsLogSmoothOver.isMonomialIdeal_span_singleton {k : Type u} [Field k]
    [IsAlgClosed k] [CharZero k] {B W : Scheme.{u}} {sB : B ⟶ Spec (.of k)}
    {DB : Mori.Divisor B} {f : W ⟶ B} {DW : W.IdealSheafData}
    (hW : IsLogSmoothOver sB DB f DW) (O : W.Opens) (g : Γ(W, O))
    (hg : (O : Set W) \ DW.support ⊆ W.basicOpen g) :
    IsMonomialIdeal sB DB (O.ι ≫ f) (DW.comap O.ι)
      (Scheme.IdealSheafData.ofIdealTop (Ideal.span {O.topIso.inv g})) := by
  haveI : IsReduced DW.subscheme := hW.isReduced
  have hrad : (DW.comap O.ι).radical = DW.comap O.ι :=
    radical_comap_eq_comap_of_smooth_aux DW O.ι
  have hW' : IsLogSmoothOver sB DB (O.ι ≫ f) (DW.comap O.ι).radical := hW.comp_of_smooth O.ι
  have key : IsMonomialIdeal sB DB (O.ι ≫ f) (DW.comap O.ι).radical
      (Scheme.IdealSheafData.ofIdealTop (Ideal.span {O.topIso.inv g})) := by
    rw [hW'.isMonomialIdeal_iff]
    intro V δ hδ a ha
    letI := Mori.sectionAlgebra ((O.ι ≫ f) ≫ sB) V.1
    set s : Γ(O.toScheme, V.1) :=
      O.toScheme.presheaf.map (homOfLE (le_top : V.1 ≤ ⊤)).op (O.topIso.inv g) with hs_def
    have hs : ∀ (y : O.toScheme) (hy : y ∈ V.1), y ∉ (DW.comap O.ι).radical.support →
        IsUnit (O.toScheme.presheaf.germ V.1 y hy s) := by
      intro y hy hny
      rw [Scheme.IdealSheafData.support_radical, Scheme.IdealSheafData.support_comap] at hny
      have hy1 : O.ι y ∈ W.basicOpen g := hg ⟨y.2, hny⟩
      have h1 := isUnit_germ_topIso_inv_aux O g y hy1
      rw [hs_def, TopCat.Presheaf.germ_res_apply]
      exact h1
    have hdvd := dvd_derivation_of_isLogSmoothOver_aux hW' V s hs δ
      ((Resolution.mem_logDerivations_iff _ _ _ δ).1 hδ)
    rw [Scheme.IdealSheafData.ofIdealTop_ideal, Ideal.map_span, Set.image_singleton] at ha ⊢
    rw [Ideal.mem_span_singleton] at ha ⊢
    obtain ⟨b, rfl⟩ := ha
    obtain ⟨t, ht⟩ := hdvd
    rw [Derivation.leibniz, ht]
    exact ⟨δ b + b * t, by simp only [smul_eq_mul]; ring⟩
  rwa [hrad] at key

end MMP
