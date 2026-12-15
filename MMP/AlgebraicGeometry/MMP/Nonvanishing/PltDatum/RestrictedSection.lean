module
public import Mathlib
public import MMP.Attr
public import MMP.AlgebraicGeometry.MMP.Nonvanishing.PltDatum.AdjunctionBoundary
public import MMP.AlgebraicGeometry.MMP.Nonvanishing.PltDatum.Defs
public import MMP.AlgebraicGeometry.DeRham.RationalForms.FormDivisor
public import MMP.AlgebraicGeometry.MMP.MinimalModel.LogTerminalModel
public import MMP.AlgebraicGeometry.MMP.Fourfold.FixedParts
public import MMP.AlgebraicGeometry.Divisor.DivisorialSheaf
public import MMP.AlgebraicGeometry.Divisor.DivisorialPullback
public import MMP.AlgebraicGeometry.MMP.Nonvanishing.PltDatum.AdjunctionRestriction
public import MMP.AlgebraicGeometry.MMP.Nonvanishing.PltDatum.ModelAdjunctionExists
public import MMP.AlgebraicGeometry.MMP.Nonvanishing.PltDatum.CartierMultiples
public import MMP.AlgebraicGeometry.Divisor.Restriction.Cartier
public import MMP.AlgebraicGeometry.Divisor.Restriction.Linearity

/-!
# Nonvanishing of sections restricted to a divisor on a log terminal model

Let `X` be a smooth projective complex variety of dimension `n + 1` with canonical divisor `K_X`,
let `S` be a prime divisor of `X`, `B` an effective `ℝ`-divisor and `A₀` an ample `ℚ`-divisor, and
let `D` be a `BCHM.NonvanishingPltDatum` for `(X, S, B, A₀)`. It supplies an ample `ℚ`-divisor `H`,
a real number `α > 0` and an ample `ℚ`-divisor `A = A' / a` with `A'` reduced and `a ≥ 2`. Write
`Δ(B', t) = S + A + B' + t H` for `B'` supported on the components of `B` with `‖B' - B‖ < α t`.
Let `ψ : X ⤏ Z` be a log terminal model of `K_X + Δ(B', t)`, `K_Z = ψ_* K_X`, `T = ψ_* S`, a normal
prime divisor of `Z`, and `j : T → Z` the inclusion. Let `B''` be supported on the components of
`B`, let `K_T` be a canonical divisor of `T` and `Ψ_ψ(B'')` the adjunction boundary, so that
`(K_Z + ψ_*(S + A + B''))|_T = K_T + Ψ_ψ(B'')`, and let `b, c ≥ 1` be integers such that

* for every integer `s ≥ 1` with `s (K_T + Ψ_ψ(B''))` Cartier, `b s (K_T + Ψ_ψ(B''))` is free;
* for every integer `s ≥ 1` with `s (K_Z + ψ_*(S + A + B''))` integral,
  `c s (K_Z + ψ_*(S + A + B''))` is Cartier.

If `m ≥ 1` is divisible by `a b c` and `(m / (b c)) B''` is integral, then
`H⁰(T, j^* 𝒪_Z(m (K_Z + ψ_*(S + A + B'')))) ≠ 0`.

## Main results

* `BCHM.NonvanishingPltDatum.nontrivial_sections_pullback_divisorialSheaf`: the nonvanishing
  `H⁰(T, j^* 𝒪_Z(m (K_Z + ψ_*(S + A + B'')))) ≠ 0`.

## Implementation notes

Varieties are complex varieties in `Scheme.{0}`, with structure morphisms to `Spec ℂ`, and the log
terminal model is over `Spec ℂ`. The conditions on `(B', t)` are `B'.support ⊆ B.support` and
`‖B' - B‖ < α t`; [BCHM] also asks for `t ≤ 1`, which is not needed. That `T = ψ_* S` is the
equation `Mori.RationalMap.transformDivisor ψ (Finsupp.single S 1) = Finsupp.single T 1`, and `T`
carries its reduced closed subscheme structure `T.idealSheaf.subscheme`, assumed normal; `j` is its
closed immersion `T.idealSheaf.subschemeι`.

The adjunction boundary `Ψ_ψ(B'')` and the canonical divisor `K_T = div_T(ρ_T)` are those of
`BCHM.NonvanishingPltDatum.IsAdjunctionBoundary`, which relates a rational top form `σ_Z` on `Z`, a
rational top form `ρ_T` on `T` and a boundary `Θ` on `T`; the condition on `b` is asked of every
such triple `(σ_Z, ρ_T, Θ)`. As in [BCHM], `K_Z = ψ_* K_X`, so
`K_Z + ψ_*(S + A + B'') = ψ_*(K_X + S + A + B'')`. An `ℝ`-divisor is integral when it is the image
of a divisor, and Cartier when that divisor is; freeness is `Fourfold.IsRelativelyFreeDivisor` over
`Spec ℂ`. The divisor `m (K_Z + ψ_*(S + A + B''))` enters as a divisor `L` on `Z` with that image.
The positivity of `b` and `c` is not assumed, as it follows from `a b c ∣ m` and `m ≠ 0`. `H⁰` is
the module of sections over the whole of `T`, and it is nonzero when it is nontrivial.

## References

* [C. Birkar, P. Cascini, C. Hacon, J. McKernan, *Existence of minimal models for varieties of
  log general type*][BCHM], §5 (the purely log terminal case of non-vanishing), proof of
  Lemma 5.2
-/

open CategoryTheory AlgebraicGeometry

attribute [local instance] AlgebraicGeometry.PrimeDivisor.integral

namespace MMP.BCHM.NonvanishingPltDatum

open MMP.Mori MMP.Flips

/-- A relatively free Cartier divisor on an integral scheme over a point has a nonzero global
section of its divisorial sheaf. -/
private theorem nontrivial_sections_of_isRelativelyFreeDivisor {T : Scheme.{0}} [IsIntegral T]
    [IsLocallyNoetherian T] [IsNormal T] (f : T ⟶ Spec (.of ℂ)) {M : Divisor T}
    (hM : M.IsCartier) (hfree : Fourfold.IsRelativelyFreeDivisor f M) :
    Nontrivial Γ(M.divisorialSheaf, ⊤) := by
  obtain ⟨x⟩ := (inferInstance : Nonempty T)
  obtain ⟨U, hxU, ψ, h1, -⟩ :=
    Fourfold.exists_coeff_add_ord_eq_zero_of_isRelativelyFree f hM hfree x
  have hU : U = ⊤ := by
    refine top_unique fun y _ => ?_
    have : Subsingleton (Spec (.of ℂ)) := inferInstance
    rw [Subsingleton.elim y (f x)]
    exact hxU
  subst hU
  let e : M.divisorialSheaf.val.obj (Opposite.op ⊤) :=
    ⟨fun Z' => (ψ : RationalFunctions T) Z'.1, fun P hP => by
      refine Or.inr ?_
      change WithZero.exp (-M.coeff P) ≤ P.valuation ((ψ : RationalFunctions T) P.component)
      have := h1 P (by simpa using hP)
      rw [P.valuation_component, WithZero.exp_le_exp]
      linarith⟩
  haveI : Nontrivial (M.divisorialSubmodule ⊤) := by
    refine ⟨⟨e, 0, fun h => ?_⟩⟩
    obtain ⟨Z0, hZ0⟩ : ∃ Z' : irreducibleComponents T, x ∈ Z'.1 :=
      ⟨pointComponent x, mem_pointComponent x⟩
    have h2 := congrFun (congrArg Subtype.val h) ⟨Z0, trivial⟩
    exact (ψ.isUnit.map (Pi.evalRingHom _ Z0)).ne_zero h2
  exact this

/-- Nontriviality of global sections is invariant under isomorphism of modules. -/
private theorem nontrivial_sections_of_iso {X : Scheme.{0}} {F G : X.Modules} (e : F ≅ G)
    (h : Nontrivial Γ(F, ⊤)) : Nontrivial Γ(G, ⊤) := by
  obtain ⟨a, b, hab⟩ := h
  refine ⟨e.hom.app ⊤ a, e.hom.app ⊤ b, fun h => hab ?_⟩
  have h1 := congrArg (e.inv.app ⊤) h
  have h2 : ∀ x : Γ(F, ⊤), e.inv.app ⊤ (e.hom.app ⊤ x) = x := fun x => by
    exact congrArg (fun φ : F ⟶ F => φ.app ⊤ x) e.hom_inv_id
  rwa [h2, h2] at h1

private theorem transformDivisor_mapCoeffsAddMonoidHom_aux {X' Y' : Scheme.{0}} {R S : Type*}
    [AddCommGroup R] [AddCommGroup S] (f : R →+ S) (φ : X'.RationalMap Y')
    (D : DivisorWithCoeffs R X') :
    RationalMap.transformDivisor φ (DivisorWithCoeffs.mapCoeffsAddMonoidHom f D) =
      DivisorWithCoeffs.mapCoeffsAddMonoidHom f (RationalMap.transformDivisor φ D) := by
  classical
  induction D using Finsupp.induction_linear with
  | zero => simp only [map_zero]
  | add D D' h h' => simp only [map_add, h, h']
  | single P r =>
    have h1 : ∀ (Z : Scheme.{0}) (Q : Mori.PrimeDivisor Z),
        DivisorWithCoeffs.mapCoeffsAddMonoidHom f (Finsupp.single Q r) =
          Finsupp.single Q (f r) := fun Z Q => by
      rw [DivisorWithCoeffs.mapCoeffsAddMonoidHom_apply]
      exact Finsupp.mapRange_single
    rw [h1, RationalMap.transformDivisor_single, RationalMap.transformDivisor_single]
    rcases RationalMap.transformPrimeDivisor φ P with _ | Q
    · exact (map_zero (DivisorWithCoeffs.mapCoeffsAddMonoidHom f)).symm
    · exact (h1 Y' Q).symm

private theorem transformDivisor_toRDivisor_aux {X' Y' : Scheme.{0}} (φ : X'.RationalMap Y')
    (D : Divisor X') :
    RationalMap.transformDivisor φ (Divisor.toRDivisor D) =
      Divisor.toRDivisor (RationalMap.transformDivisor φ D) :=
  transformDivisor_mapCoeffsAddMonoidHom_aux _ φ D

/-- From `ψ_* (single S 1) = single T 1` one reads off `ψ_* S = T`. -/
private theorem transformPrimeDivisor_eq_some_of_single {X Z : Scheme.{0}}
    {ψ : X.RationalMap Z} {S : Mori.PrimeDivisor X} {T : Mori.PrimeDivisor Z}
    (hT : Mori.RationalMap.transformDivisor ψ (Finsupp.single S (1 : ℝ)) = Finsupp.single T 1) :
    Mori.RationalMap.transformPrimeDivisor ψ S = some T := by
  rcases h : Mori.RationalMap.transformPrimeDivisor ψ S with _ | T3
  · rw [Mori.RationalMap.transformDivisor_single_of_eq_none h] at hT
    have := congrArg (fun F => F T) hT
    simp at this
  · rw [Mori.RationalMap.transformDivisor_single_of_eq_some h] at hT
    have := Finsupp.single_left_injective (one_ne_zero (α := ℝ)) hT
    rw [this]

/-- The coefficient of a divisor with a restriction along the divisor `P` vanishes. -/
private theorem coeff_eq_zero_of_isRestriction {X S : Scheme.{0}} [IsLocallyNoetherian X]
    [IsNormal X] [IsLocallyNoetherian S] [IsNormal S] {j : S ⟶ X} {P : Mori.PrimeDivisor X}
    {D : RDivisor X} {G : RDivisor S} (h : RDivisor.IsRestriction j P D G) : D.coeff P = 0 := by
  obtain ⟨m, r, L, L', -, hLP, hD, -, -⟩ := h
  rw [hD, DivisorWithCoeffs.coeff_apply, Finsupp.finset_sum_apply]
  refine Finset.sum_eq_zero fun i _ => ?_
  rw [Finsupp.smul_apply, ← DivisorWithCoeffs.coeff_apply, Divisor.coeff_toRDivisor, hLP i]
  simp

/-- The generic point of an integral closed subscheme with image `P` is mapped to the generic
point of `P`. -/
private theorem map_componentGenericPoint_eq_aux {X S : Scheme.{0}} [IsLocallyNoetherian X]
    [IsNormal X] [IsIntegral S] {j : S ⟶ X} (P : Mori.PrimeDivisor X)
    (hP : Set.range j.base = (P.support : Set X)) (Z : irreducibleComponents S) :
    j (componentGenericPoint S Z) = P.genericPoint := by
  have hZ : (Z : Set S) = Set.univ := by
    have h : ∀ T ∈ irreducibleComponents S, T = Set.univ := by
      rw [irreducibleComponents_eq_singleton]; exact fun T hT => hT
    exact h _ Z.2
  have hgen : IsGenericPoint (componentGenericPoint S Z) (Set.univ : Set S) :=
    hZ ▸ isGenericPoint_componentGenericPoint S Z
  have hξ : P.genericPoint ∈ Set.range j.base := by
    rw [hP, AlgebraicGeometry.PrimeDivisor.support_eq_closure]
    exact subset_closure rfl
  obtain ⟨s, hs⟩ := hξ
  have h1 : j (componentGenericPoint S Z) ⤳ P.genericPoint := by
    rw [← hs]
    exact j.base.hom.map_specializes (hgen.specializes (Set.mem_univ s))
  have h2 : j (componentGenericPoint S Z) ∈ Set.range j.base := ⟨_, rfl⟩
  rw [hP, AlgebraicGeometry.PrimeDivisor.support_eq_closure,
    ← specializes_iff_mem_closure] at h2
  exact (h1.antisymm h2).eq

/-- A divisor with coefficient zero along `P` does not contain the image of the generic point of
`S` in its support. -/
private theorem notMem_supp_of_coeff_eq_zero_aux {X S : Scheme.{0}} [IsLocallyNoetherian X]
    [IsNormal X] [IsIntegral S] {j : S ⟶ X} (P : Mori.PrimeDivisor X)
    (hP : Set.range j.base = (P.support : Set X)) (L : Divisor X) (hL : L.coeff P = 0) :
    ∀ Z : irreducibleComponents S, j (componentGenericPoint S Z) ∉ L.supp := by
  intro Z hZ
  obtain ⟨E, hE, hx⟩ := DivisorWithCoeffs.mem_supp_iff.mp hZ
  rw [map_componentGenericPoint_eq_aux P hP Z, AlgebraicGeometry.PrimeDivisor.support_eq_closure,
    ← specializes_iff_mem_closure] at hx
  obtain rfl := MMP.Positivity.PrimeDivisor.eq_of_genericPoint_specializes hx
  exact hE hL

/-- Let `D` be a `NonvanishingPltDatum` for `(X, S, B, A₀)` on a smooth projective complex variety
`X` of dimension `n + 1` with canonical divisor `K`, supplying a real number `α > 0` and ample
`ℚ`-divisors `H` and `A = A' / a`. Let `ψ : X ⤏ Z` be a log terminal model of
`K + S + A + B' + t H`, where `B'` is supported on the components of `B` and `‖B' - B‖ < α t`, and
let `T = ψ_* S`, normal, with inclusion `j : T → Z`. Let `B''` be supported on the components of
`B`, let `K_T + Ψ_ψ(B'')` be the restriction of `ψ_*(K + S + A + B'')` to `T` by adjunction, and
let `b, c ∈ ℕ` be such that `b s (K_T + Ψ_ψ(B''))` is free whenever `s ≥ 1` and
`s (K_T + Ψ_ψ(B''))` is Cartier, and `c s ψ_*(K + S + A + B'')` is Cartier whenever `s ≥ 1` and
`s ψ_*(K + S + A + B'')` is integral. If `m ≥ 1` is divisible by `a b c`, `(m / (b c)) B''` is
integral and `L = m ψ_*(K + S + A + B'')`, then `H⁰(T, j^* 𝒪_Z(L)) ≠ 0`. -/
@[mmp "lem_bnv_plt_section_restricted_section"]
public theorem nontrivial_sections_pullback_divisorialSheaf {X : Scheme.{0}}
    {sX : X ⟶ Spec (.of ℂ)} [IsSmoothVariety ℂ sX] [IsLocallyNoetherian X] [CompactSpace X]
    [IsNormal X] {n : ℕ} {K : Divisor X} {S : Mori.PrimeDivisor X} {B : RDivisor X}
    {A₀ : QDivisor X} (D : NonvanishingPltDatum sX n K S B A₀) {B' : RDivisor X} {t : ℝ}
    (hB' : B'.support ⊆ B.support) (hB'B : DivisorWithCoeffs.supNorm (B' - B) < D.α * t)
    {Z : Scheme.{0}} [IsLocallyNoetherian Z] [IsNormal Z] {sZ : Z ⟶ Spec (.of ℂ)}
    {ψ : X.RationalMap Z}
    (hψ : RationalMap.IsLogTerminalModel sX sZ sX sZ (n + 1) K
      (Finsupp.single S 1 + D.A.toRDivisor + B' + t • D.H.toRDivisor) ψ)
    {T : Mori.PrimeDivisor Z}
    (hT : Mori.RationalMap.transformDivisor ψ (Finsupp.single S (1 : ℝ)) = Finsupp.single T 1)
    [IsNormal T.idealSheaf.subscheme]
    {B'' : RDivisor X} (hB'' : B''.support ⊆ B.support) {b c : ℕ}
    (hfree :
      haveI := hψ.isQuasiProjectiveVariety_target.toIsVariety
      haveI := QuasiCompact.compactSpace_of_compactSpace sZ
      haveI := LocallyOfFiniteType.isLocallyNoetherian T.idealSheaf.subschemeι
      haveI := QuasiCompact.compactSpace_of_compactSpace T.idealSheaf.subschemeι
      ∀ (σZ : RationalTopForms sZ (n + 1))
        (ρT : RationalTopForms (T.idealSheaf.subschemeι ≫ sZ) n)
        (Θ : RDivisor T.idealSheaf.subscheme),
        D.IsAdjunctionBoundary sZ ψ T B'' σZ ρT Θ →
        ∀ s : ℕ, 0 < s → ∀ L : Divisor T.idealSheaf.subscheme, L.IsCartier →
          Divisor.toRDivisor L = (s : ℝ) • (Divisor.toRDivisor
            (formDivisor (T.idealSheaf.subschemeι ≫ sZ) ρT) + Θ) →
          Fourfold.IsRelativelyFreeDivisor (T.idealSheaf.subschemeι ≫ sZ) ((b : ℤ) • L))
    (hcartier : ∀ s : ℕ, 0 < s →
      ∀ L : Divisor Z, Divisor.toRDivisor L = (s : ℝ) • Mori.RationalMap.transformDivisor ψ
          (Divisor.toRDivisor K + Finsupp.single S 1 + D.A.toRDivisor + B'') →
        ((c : ℤ) • L).IsCartier)
    {m : ℕ} (hm : 0 < m) (habc : D.a * b * c ∣ m)
    (hB''ℤ : ∀ P, ∃ z : ℤ, ((m / (b * c) : ℕ) : ℝ) * B'' P = z)
    {L : Divisor Z}
    (hL : Divisor.toRDivisor L = (m : ℝ) • Mori.RationalMap.transformDivisor ψ
      (Divisor.toRDivisor K + Finsupp.single S 1 + D.A.toRDivisor + B'')) :
    Nontrivial Γ((Scheme.Modules.pullback T.idealSheaf.subschemeι).obj L.divisorialSheaf, ⊤) := by
  classical
  haveI hZv := hψ.isQuasiProjectiveVariety_target.toIsVariety
  haveI : IsIntegral Z := hZv.toIsIntegral
  haveI : QuasiCompact sZ := hZv.toQuasiCompact
  haveI : LocallyOfFiniteType sZ := hZv.toLocallyOfFiniteType
  haveI : CompactSpace Z := QuasiCompact.compactSpace_of_compactSpace sZ
  haveI : IsLocallyNoetherian T.idealSheaf.subscheme :=
    LocallyOfFiniteType.isLocallyNoetherian (T.idealSheaf.subschemeι ≫ sZ)
  haveI : CompactSpace T.idealSheaf.subscheme :=
    T.idealSheaf.subschemeι.isClosedEmbedding.compactSpace
  have hψb : BCHM.RationalMap.IsBirationalContractionOver sX sZ ψ :=
    hψ.isNegative.isBirationalContractionOver
  have hQ : Fourfold.IsQFactorial sZ := hψ.isQFactorial_target
  have hTS := transformPrimeDivisor_eq_some_of_single hT
  have hP : Set.range T.idealSheaf.subschemeι.base = (T.support : Set Z) :=
    T.idealSheaf.range_subschemeι
  obtain ⟨t', ht'⟩ := habc
  have hb : 0 < b := by
    rcases Nat.eq_zero_or_pos b with h | h
    · subst h; simp at ht'; omega
    · exact h
  have hc : 0 < c := by
    rcases Nat.eq_zero_or_pos c with h | h
    · subst h; simp at ht'; omega
    · exact h
  have hdiv : m / b = D.a * c * t' := by
    rw [ht', show D.a * b * c * t' = b * (D.a * c * t') by ring]
    exact Nat.mul_div_cancel_left _ hb
  have hs'pos : 0 < D.a * c * t' := by
    rw [← hdiv]
    exact Nat.div_pos (Nat.le_of_dvd hm ⟨D.a * c * t', by rw [ht']; ring⟩) hb
  have hms : (m : ℝ) = (b : ℝ) * ((D.a * c * t' : ℕ) : ℝ) := by
    rw [ht']; push_cast; ring
  obtain ⟨σZ, ρT, Θ, hΘ⟩ :=
    exists_isAdjunctionBoundary D hψb hQ hTS (B'' := B'') ⟨B'', 0, hB'', by simp⟩
  have hres := hΘ.isRestriction hψb
  obtain ⟨L0, hL0, hL0c⟩ := exists_isCartier_eq_smul_transformDivisor D ψ B'' (c := c)
    hcartier (m := m / b) (by rw [hdiv]; exact hs'pos) ⟨t', hdiv⟩
    (by rw [Nat.div_div_eq_div_mul]; exact hB''ℤ)
  rw [hdiv] at hL0
  have hadd : ∀ x y : RDivisor X, RationalMap.transformDivisor ψ (x + y) =
      RationalMap.transformDivisor ψ x + RationalMap.transformDivisor ψ y :=
    fun x y => (RationalMap.transformDivisorₗ ℝ ψ).map_add x y
  have hW : Divisor.toRDivisor (RationalMap.transformDivisor ψ K) + Finsupp.single T 1 +
      RationalMap.transformDivisor ψ (D.A.toRDivisor + B'') =
      RationalMap.transformDivisor ψ
        (Divisor.toRDivisor K + Finsupp.single S 1 + D.A.toRDivisor + B'') := by
    rw [← transformDivisor_toRDivisor_aux, ← hT]
    simp only [hadd]
    abel
  have hres1 : RDivisor.IsRestriction T.idealSheaf.subschemeι T
      (RationalMap.transformDivisor ψ
        (Divisor.toRDivisor K + Finsupp.single S 1 + D.A.toRDivisor + B''))
      (Divisor.toRDivisor (formDivisor (T.idealSheaf.subschemeι ≫ sZ) ρT) + Θ) := by
    rw [← hW]; exact hres
  have hres2 : RDivisor.IsRestriction T.idealSheaf.subschemeι T (Divisor.toRDivisor L0)
      (((D.a * c * t' : ℕ) : ℝ) • (Divisor.toRDivisor
        (formDivisor (T.idealSheaf.subschemeι ≫ sZ) ρT) + Θ)) := by
    have := RDivisor.IsRestriction.smul_add_smul hres1 hres1 ((D.a * c * t' : ℕ) : ℝ) 0
    rw [hL0]
    simpa using this
  have hLc0 : L0.coeff T = 0 := by
    have h := coeff_eq_zero_of_isRestriction hres2
    rw [Divisor.coeff_toRDivisor] at h
    exact_mod_cast h
  have hB := notMem_supp_of_coeff_eq_zero_aux (j := T.idealSheaf.subschemeι) T hP L0 hLc0
  have hpb := Divisor.isPullback_pullback hL0c hB
  have hL0'c := hL0c.isCartier_pullback _ hB
  have hL0'eq := ((Divisor.IsPullback.isRestriction_toRDivisor_iff hP hL0c hpb _).1 hres2).symm
  have hfreeT := hfree σZ ρT Θ hΘ (D.a * c * t') hs'pos _ hL0'c hL0'eq
  have hLeq : L = (b : ℤ) • L0 := by
    have h1 : Divisor.toRDivisor L = Divisor.toRDivisor ((b : ℤ) • L0) := by
      rw [hL, map_zsmul, hL0, ← Int.cast_smul_eq_zsmul ℝ, smul_smul, hms]
      simp
    ext P
    have := congrArg (fun G : RDivisor Z => G.coeff P) h1
    simp only [Divisor.coeff_toRDivisor] at this
    exact_mod_cast this
  subst hLeq
  have hbc : ((b : ℤ) • L0).IsCartier := hL0c.zsmul _
  have hBL := notMem_supp_of_coeff_eq_zero_aux (j := T.idealSheaf.subschemeι) T hP
    ((b : ℤ) • L0) (by rw [DivisorWithCoeffs.coeff_smul, hLc0]; simp)
  obtain ⟨e⟩ := Divisor.nonempty_divisorialSheaf_pullback_iso hbc T.idealSheaf.subschemeι hBL
  have hpbb := (hpb.zsmul hL0c (b : ℤ) hBL).pullback_eq hbc
  rw [hpbb] at e
  exact nontrivial_sections_of_iso e
    (nontrivial_sections_of_isRelativelyFreeDivisor _ (hL0'c.zsmul _) hfreeT)

end MMP.BCHM.NonvanishingPltDatum
