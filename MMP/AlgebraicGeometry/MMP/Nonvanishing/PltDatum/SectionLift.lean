module
public import Mathlib
public import MMP.Attr
public import MMP.AlgebraicGeometry.MMP.Nonvanishing.PltDatum.Defs
public import MMP.AlgebraicGeometry.MMP.MinimalModel.LogTerminalModel
public import MMP.AlgebraicGeometry.MMP.Nonvanishing.PltFloorSectionLift
public import MMP.AlgebraicGeometry.MMP.Nonvanishing.PltDatum.TransportCartier
public import MMP.AlgebraicGeometry.Divisor.DivisorialSheaf
public import MMP.AlgebraicGeometry.MMP.Nonvanishing.PltDatum.ModelPlt
public import MMP.AlgebraicGeometry.MMP.Nonvanishing.PltDatum.FamilyNegative
public import MMP.AlgebraicGeometry.MMP.Nonvanishing.PltDatum.FamilyBig
public import MMP.AlgebraicGeometry.MMP.Nonvanishing.PltDatum.KltBoundaryAmplePart
public import MMP.AlgebraicGeometry.Divisor.SectionAlgebra.NonPositiveSections
public import MMP.AlgebraicGeometry.MMP.MinimalModel.NonPositiveContractionBig
public import MMP.AlgebraicGeometry.Morphisms.Birational.BirationalFunctionField

/-!
# Lifting sections from a prime divisor on a log terminal model

Let `X` be a smooth projective complex variety of dimension `n + 1`, with structure morphism
`sX : X ⟶ Spec ℂ` and canonical divisor `K`, let `S` be a prime divisor of `X`, `B` an `ℝ`-divisor
and `A₀` a `ℚ`-divisor on `X`, and let `D : BCHM.NonvanishingPltDatum sX n K S B A₀` be a plt
datum. Write `A = D.A` and `H = D.H` for the ample `ℚ`-divisors of `D`, and `α = D.α` for the
radius of `D`, a real number with `0 < α ≤ 1`. Let `B'` be an `ℝ`-divisor supported on the
components of `B` and `t ≤ 1` a rational number with `‖B' - B‖ < α t`, and put
`Δ(B', t) = S + A + B' + t H`. Let `ψ : X ⤏ Z` be a log terminal model of `K_X + Δ(B', t)` such
that `T = ψ_* S` is a prime divisor of `Z`, and let `j : T → Z` be its inclusion. Let `m ≥ 2` be an
integer such that `m A` and `m B'` are divisors, `A - m t H` is ample, `m (K_Z + ψ_*(S + A + B'))`
is Cartier on an open neighbourhood of `T`, and `H⁰(T, j^* 𝒪_Z(m (K_Z + ψ_*(S + A + B')))) ≠ 0`.
Then `H⁰(X, 𝒪_X(m (K_X + S + A + B'))) ≠ 0`.

The pair `(Z, ψ_*(S + A + B'))` is plt with round-down `T`, `ψ_* A ∼_ℚ (m - 1) t ψ_* H + G` for
some `G ≥ 0` with `(Z, G + ψ_* B')` klt, and `K_Z + ψ_* Δ(B', t)` is nef and big. By
Kawamata–Viehweg vanishing, a nonzero section of `j^* 𝒪_Z(m (K_Z + ψ_*(S + A + B')))` on `T` lifts
to a nonzero section of `𝒪_Z(m (K_Z + ψ_*(S + A + B')))` on `Z`, and since `ψ` is
`(K_X + S + A + B')`-negative, a nonzero section of `𝒪_Z(m (K_Z + ψ_*(S + A + B')))` on `Z` gives a
nonzero section of `𝒪_X(m (K_X + S + A + B'))` on `X`.

## Main results

* `BCHM.NonvanishingPltDatum.divisorialSubmodule_roundDown_smul_ne_bot_of_isLogTerminalModel`:
  the nonvanishing `H⁰(X, 𝒪_X(m (K_X + S + A + B'))) ≠ 0`.

## Implementation notes

Varieties are complex varieties in `Scheme.{0}`, and the log terminal model is over `Spec ℂ`, of
dimension `n + 1`. The norm `‖B' - B‖` is `DivisorWithCoeffs.supNorm (B' - B)`. The number `t` is
a rational number, cast to `ℝ`. That `m A` and `m B'` are divisors is that their coefficients are
integers; integrality of `m B'` makes `B'` a `ℚ`-divisor, so `B'` is not assumed to be a
`ℚ`-divisor separately.

The canonical divisor of `Z` is `K_Z = ψ_* K_X`. Since `m (K_X + S + A + B')` is integral, it is
the divisor `E = ⌊m (K_X + S + A + B')⌋`, and `m (K_Z + ψ_*(S + A + B')) = ψ_* E`. The strict
transform `T` is a prime divisor of `Z` with `ψ_* S = T`, carrying its reduced structure, and `j`
is the closed immersion of the reduced subscheme `T` into `Z`. That `ψ_* E` is Cartier on an open
`V ⊇ T` means that `DivisorWithCoeffs.restrictOpen V (ψ_* E)` is Cartier. Sections on `T` are the
zeroth cohomology `cohomologyOverField ℂ` of `j^* 𝒪_Z(ψ_* E)`, and sections on `X` of the integral
`ℝ`-divisor `m (K_X + S + A + B')` are those of its round-down.

## References

* [C. Birkar, P. Cascini, C. Hacon, J. McKernan, *Existence of minimal models for varieties of
  log general type*][BCHM], §5 (the purely log terminal case of non-vanishing), proof of
  Lemma 5.2
-/

open CategoryTheory AlgebraicGeometry

attribute [local instance] AlgebraicGeometry.PrimeDivisor.integral

namespace MMP.BCHM.NonvanishingPltDatum

open MMP.Mori MMP.Flips

section Aux

/-- The push-forward of divisors commutes with the change of coefficients `ℤ → ℝ`. -/
private theorem transformDivisor_toRDivisor_Z {X' Y' : Scheme.{0}} (φ : X'.RationalMap Y')
    (D : Divisor X') :
    Mori.RationalMap.transformDivisor φ (Divisor.toRDivisor D) =
      Divisor.toRDivisor (Mori.RationalMap.transformDivisor φ D) := by
  classical
  induction D using Finsupp.induction_linear with
  | zero => simp only [map_zero]
  | add D D' h h' => simp only [map_add, h, h']
  | single P r =>
    have h1 : ∀ (Z : Scheme.{0}) (Q : Mori.PrimeDivisor Z),
        Divisor.toRDivisor (Finsupp.single Q r) = Finsupp.single Q (r : ℝ) := fun Z Q => by
      rw [Divisor.toRDivisor]
      rw [DivisorWithCoeffs.mapCoeffsAddMonoidHom_apply]
      exact Finsupp.mapRange_single
    rw [h1, Mori.RationalMap.transformDivisor_single, Mori.RationalMap.transformDivisor_single]
    rcases Mori.RationalMap.transformPrimeDivisor φ P with _ | Q
    · exact (map_zero Divisor.toRDivisor).symm
    · exact (h1 Y' Q).symm

/-- The push-forward commutes with the change of coefficients `ℚ → ℝ`. -/
private theorem transformDivisor_toRDivisor_Q {X' Y' : Scheme.{0}} (φ : X'.RationalMap Y')
    (D : QDivisor X') :
    Mori.RationalMap.transformDivisor φ (QDivisor.toRDivisor D) =
      QDivisor.toRDivisor (Mori.RationalMap.transformDivisor φ D) := by
  classical
  induction D using Finsupp.induction_linear with
  | zero => simp only [map_zero]
  | add D D' h h' => simp only [map_add, h, h']
  | single P r =>
    have h1 : ∀ (Z : Scheme.{0}) (Q : Mori.PrimeDivisor Z),
        QDivisor.toRDivisor (Finsupp.single Q r) = Finsupp.single Q (r : ℝ) := fun Z Q => by
      rw [QDivisor.toRDivisor]
      rw [DivisorWithCoeffs.mapCoeffsAddMonoidHom_apply]
      exact Finsupp.mapRange_single
    rw [h1, Mori.RationalMap.transformDivisor_single, Mori.RationalMap.transformDivisor_single]
    rcases Mori.RationalMap.transformPrimeDivisor φ P with _ | Q
    · exact (map_zero QDivisor.toRDivisor).symm
    · exact (h1 Y' Q).symm

private theorem transformDivisor_smul_aux {X' Y' : Scheme.{0}} (φ : X'.RationalMap Y') (r : ℝ)
    (E : RDivisor X') :
    Mori.RationalMap.transformDivisor φ (r • E) = r • Mori.RationalMap.transformDivisor φ E :=
  (Mori.RationalMap.transformDivisorₗ ℝ φ).map_smul r E

/-- The round-down of an `ℝ`-divisor with integral coefficients is that divisor. -/
private theorem toRDivisor_roundDown_of_integral {Y : Scheme.{0}} (E : RDivisor Y)
    (h : ∀ P, ∃ z : ℤ, E P = z) :
    Divisor.toRDivisor (DivisorWithCoeffs.roundDown E) = E := by
  refine DivisorWithCoeffs.ext' fun P => ?_
  rw [Divisor.coeff_toRDivisor, DivisorWithCoeffs.coeff_roundDown]
  obtain ⟨z, hz⟩ := h P
  have : E.coeff P = z := hz
  rw [this]
  simp

private theorem toRDivisor_injective_aux {Y : Scheme.{0}} :
    Function.Injective (Divisor.toRDivisor (X := Y)) := by
  intro E E' h
  refine DivisorWithCoeffs.ext' fun P => ?_
  have := congrArg (fun F : RDivisor Y => F.coeff P) h
  simpa [Divisor.coeff_toRDivisor] using this

private theorem roundDown_toRDivisor_aux {Y : Scheme.{0}} (E : Divisor Y) :
    DivisorWithCoeffs.roundDown (Divisor.toRDivisor E) = E :=
  toRDivisor_injective_aux (toRDivisor_roundDown_of_integral _ fun P => ⟨E P, rfl⟩)

/-- A divisor whose restriction to an open `V` is Cartier has a local equation near every point
of `V`. -/
private theorem exists_isLocalEquation_of_isCartier_restrictOpen {X : Scheme.{0}} [IsIntegral X]
    [IsLocallyNoetherian X] [IsNormal X] {D : Divisor X} {V : X.Opens}
    (hD : Divisor.IsCartier (DivisorWithCoeffs.restrictOpen V D)) {x : X} (hx : x ∈ V) :
    ∃ W : X.Opens, x ∈ W ∧ ∃ φ : (RationalFunctions X)ˣ, D.IsLocalEquation W φ := by
  have : Nonempty V := ⟨⟨x, hx⟩⟩
  have : IsDominant V.ι := Opens.isDominant_ι (V.isOpen.dense ⟨x, hx⟩)
  obtain ⟨W, hxW, φ', hφ'⟩ := hD ⟨x, hx⟩
  obtain ⟨g', hg', hφg'⟩ := MMP.Positivity.exists_ord_eq_of_units φ'
  obtain ⟨g, rfl⟩ := (functionFieldMap_bijective_of_isOpenImmersion V.ι ⊤
    ⟨⟨x, hx⟩, trivial⟩).2 g'
  obtain ⟨φ, hφ⟩ := MMP.Positivity.exists_units_of_ne_zero (g := g)
    (fun h0 => hg' (by rw [h0, map_zero]))
  refine ⟨V.ι ''ᵁ W, ⟨⟨x, hx⟩, hxW, rfl⟩, φ, fun E hE => ?_⟩
  have hEW : E.genericPoint ∈ V.ι ''ᵁ W := (E.genericPoint_mem_iff _).2 hE
  obtain ⟨y, hyW, hy⟩ := hEW
  obtain ⟨E₀, rfl⟩ := (OpenWeilRestriction.mem_range_primeDivisorMap_iff V.ι E).2 ⟨y, hy⟩
  have hgp : V.ι E₀.genericPoint = V.ι y :=
    (OpenWeilRestriction.genericPoint_primeDivisorMap _ _).symm.trans hy.symm
  have hE₀ : (E₀.support ∩ (W : Set V)).Nonempty := by
    rw [← PrimeDivisor.genericPoint_mem_iff]
    have : E₀.genericPoint = y := V.ι.isOpenEmbedding.injective hgp
    change E₀.genericPoint ∈ W
    rw [this]
    exact hyW
  have h1 := hφ' E₀ hE₀
  rw [DivisorWithCoeffs.coeff_restrictOpen] at h1
  rw [h1, hφg', hφ, MMP.Positivity.ord_functionFieldMap_of_isIso V.ι E₀ _
    (OpenWeilRestriction.genericPoint_primeDivisorMap _ _).symm]

/-- Sections of the round-down on the target of a non-positive birational contraction give
sections on the source. -/
private theorem divisorialSubmodule_ne_bot_of_isNonPositive
    {X Z : Scheme.{0}} [IsIntegral X] [IsLocallyNoetherian X] [IsNormal X]
    [IsIntegral Z] [IsLocallyNoetherian Z] [IsNormal Z]
    {sX : X ⟶ Spec (.of ℂ)} {sZ : Z ⟶ Spec (.of ℂ)}
    (hX : IsNormalVariety ℂ sX) (hZ : IsNormalVariety ℂ sZ) {ψ : X.RationalMap Z}
    {D : RDivisor X} (hψ : RationalMap.IsNonPositive sX sZ sX sZ ψ D) (m : ℕ) {L : Divisor Z}
    (hL : L = DivisorWithCoeffs.roundDown ((m : ℝ) • Mori.RationalMap.transformDivisor ψ D))
    (hsec : Nontrivial (cohomologyOverField ℂ sZ L.divisorialSheaf 0)) :
    (DivisorWithCoeffs.roundDown ((m : ℝ) • D)).divisorialSubmodule ⊤ ≠ ⊥ := by
  obtain ⟨t, ht⟩ := hψ.isBirationalContractionOver.isBirational.exists_functionField_ringHom
  haveI : Nontrivial Γ(L.divisorialSheaf, ⊤) :=
    (Equiv.nontrivial_congr
      (cohomologyOverFieldZeroIsoSections ℂ sZ L.divisorialSheaf).toLinearEquiv.toEquiv).1 hsec
  haveI : Nontrivial (L.divisorialSubmodule ⊤) := this
  obtain ⟨⟨φ, hφ⟩, h0⟩ := exists_ne (0 : L.divisorialSubmodule ⊤)
  have hφ0 : φ ≠ 0 := fun h => h0 (Subtype.ext h)
  set g : Z.functionField := rationalFunctionsEquivFunctionField Z
    (rationalFunctionsPresheafTopEquiv Z φ) with hg
  have hgφ : (rationalFunctionsPresheafTopEquiv Z).symm
      ((rationalFunctionsEquivFunctionField Z).symm g) = φ := by
    simp [hg]
  have hg0 : g ≠ 0 := by
    intro h
    apply hφ0
    rw [← hgφ, h]
    simp
  have hid : ∀ (Y : Scheme.{0}) (f : Y ⟶ Spec (.of ℂ))
      (x : ToType ((rationalFunctionsPresheaf Y).obj (Opposite.op ⊤))),
      (rationalFunctionsPresheaf Y).map (homOfLE le_top : f ⁻¹ᵁ ⊤ ⟶ ⊤).op x = x := by
    intro Y f x
    have : (homOfLE le_top : f ⁻¹ᵁ ⊤ ⟶ ⊤) = 𝟙 _ := Subsingleton.elim _ _
    rw [this]
    simp
    rfl
  have key := (RationalMap.IsNonPositive.mem_divisorialSubmodule_roundDown_iff hX hZ hψ t ht m
    ⊤ g).2 (by rw [hid, hgφ, ← hL]; exact hφ)
  rw [hid] at key
  refine (Submodule.ne_bot_iff _).2 ⟨_, key, ?_⟩
  intro h
  apply hg0
  apply t.injective
  rw [map_zero]
  have := congrArg (fun y => (rationalFunctionsEquivFunctionField X)
    ((rationalFunctionsPresheafTopEquiv X) y)) h
  simpa using this

/-- A negative birational contraction is non-positive. -/
private theorem isNonPositive_of_isNegative {k : Type} [Field k] {X Y U : Scheme.{0}}
    [IsLocallyNoetherian X] [IsNormal X] [IsLocallyNoetherian Y] [IsNormal Y]
    {sX : X ⟶ Spec (.of k)} {sY : Y ⟶ Spec (.of k)} {π : X ⟶ U} {πY : Y ⟶ U}
    {φ : X.RationalMap Y} {D : RDivisor X} (h : RationalMap.IsNegative sX sY π πY φ D) :
    RationalMap.IsNonPositive sX sY π πY φ D := by
  refine ⟨h.isBirationalContractionOver, ?_⟩
  obtain ⟨W, p, q, hres, hln, hno, pD, qD, h1, h2, h3, h4, -⟩ := h.exists_commonResolution
  exact ⟨W, p, q, hres, hln, hno, pD, qD, h1, h2, h3, h4⟩

/-- The coefficients of a divisor of sup norm `< r` have absolute value `< r`. -/
private theorem abs_coeff_lt_of_supNorm_lt_aux {X : Scheme.{0}} (E : RDivisor X) {r : ℝ}
    (h : DivisorWithCoeffs.supNorm E < r) (P : Mori.PrimeDivisor X) : |E.coeff P| < r := by
  refine lt_of_le_of_lt ?_ h
  by_cases hP : P ∈ E.support
  · have := Finset.le_sup (f := fun P => ‖E.coeff P‖₊) hP
    unfold DivisorWithCoeffs.supNorm
    have h2 : ((‖E.coeff P‖₊ : NNReal) : ℝ) ≤
        ((E.support.sup fun P => ‖E.coeff P‖₊ : NNReal) : ℝ) :=
      NNReal.coe_le_coe.mpr this
    simpa using h2
  · rw [Finsupp.notMem_support_iff] at hP
    rw [DivisorWithCoeffs.coeff_apply, hP]
    unfold DivisorWithCoeffs.supNorm
    simp

private theorem supNorm_nonneg_aux {X : Scheme.{0}} (E : RDivisor X) :
    0 ≤ DivisorWithCoeffs.supNorm E := by
  unfold DivisorWithCoeffs.supNorm
  exact NNReal.coe_nonneg _

/-- The coefficients of `B'`: `0 < t`, and all its coefficients lie in `[0, 1)`. -/
private theorem coeff_B'_aux {X : Scheme.{0}} {sX : X ⟶ Spec (.of ℂ)} [IsSmoothVariety ℂ sX]
    [IsLocallyNoetherian X] [CompactSpace X] [IsNormal X] {n : ℕ} {K : Divisor X}
    {S : Mori.PrimeDivisor X} {B : RDivisor X} {A₀ : QDivisor X}
    (D : NonvanishingPltDatum sX n K S B A₀) {B' : RDivisor X} {t : ℝ}
    (hB' : B'.support ⊆ B.support) (ht : t ≤ 1)
    (hB'B : DivisorWithCoeffs.supNorm (B' - B) < D.α * t) :
    (0 : ℝ) < t ∧ ∀ P, 0 ≤ B' P ∧ B' P < 1 := by
  have hα := D.α_pos
  have ht0 : (0 : ℝ) < t := by
    by_contra h
    push Not at h
    have := supNorm_nonneg_aux (B' - B)
    nlinarith
  have hB'0 : ∀ P, B P = 0 → B' P = 0 := fun P h => by
    by_contra h'
    exact (Finsupp.mem_support_iff.mp (hB' (Finsupp.mem_support_iff.mpr h'))) h
  have hnorm : ∀ P, |B' P - B P| < D.α * t := fun P => by
    have := abs_coeff_lt_of_supNorm_lt_aux (B' - B) hB'B P
    simpa [DivisorWithCoeffs.coeff_apply] using this
  have hαt : D.α * t ≤ D.α := by nlinarith
  refine ⟨ht0, fun P => ?_⟩
  by_cases hb : B P = 0
  · rw [hB'0 P hb]; exact ⟨le_refl _, one_pos⟩
  · obtain ⟨hl, hr⟩ := D.α_le_coeff P hb
    have hl' : D.α ≤ B P := hl
    have hr' : D.α ≤ 1 - B P := hr
    obtain ⟨h1, h2⟩ := abs_lt.mp (hnorm P)
    constructor <;> linarith

private theorem toRDivisor_smul_aux {Y : Scheme.{0}} (q : ℚ) (D : QDivisor Y) :
    QDivisor.toRDivisor (q • D) = (q : ℝ) • QDivisor.toRDivisor D := by
  ext Q
  change (((q • D) Q : ℚ) : ℝ) = (q : ℝ) * ((D Q : ℚ) : ℝ)
  simp

private theorem coeff_inv_smul_toQDivisor_aux {Y : Scheme.{0}} (c : ℕ) (D : Divisor Y)
    (Q : Mori.PrimeDivisor Y) :
    ((c : ℚ)⁻¹ • Divisor.toQDivisor D).coeff Q = (c : ℚ)⁻¹ * (D.coeff Q : ℚ) := by
  change ((c : ℚ)⁻¹ • Divisor.toQDivisor D) Q = _
  simp [Divisor.toQDivisor, DivisorWithCoeffs.mapCoeffs, DivisorWithCoeffs.coeff]

end Aux

/-- **Lifting a section from the strict transform of `S`.** Let `D` be a plt datum for
`(X, S, B, A₀)` on a smooth projective complex variety `X` of dimension `n + 1` with canonical
divisor `K`, and write `A = D.A`, `H = D.H` and `α = D.α`. Let `B'` be supported on the components
of `B`, `t ≤ 1` rational with `‖B' - B‖ < α t`, and `ψ : X ⤏ Z` a log terminal model of
`K + S + A + B' + t H` with `ψ_* S = T` a prime divisor, `j : T → Z` the inclusion. Let `m ≥ 2` be
such that `m A` and `m B'` are divisors and `A - m t H` is ample, and put `E = m (K + S + A + B')`.
If `ψ_* E` is Cartier on an open neighbourhood of `T` and `H⁰(T, j^* 𝒪_Z(ψ_* E)) ≠ 0`, then
`H⁰(X, 𝒪_X(E)) ≠ 0`. -/
@[mmp "lem_bnv_plt_section_lift"]
public theorem divisorialSubmodule_roundDown_smul_ne_bot_of_isLogTerminalModel
    {X : Scheme.{0}} {sX : X ⟶ Spec (.of ℂ)} [IsSmoothVariety ℂ sX] [IsLocallyNoetherian X]
    [CompactSpace X] [IsNormal X] {n : ℕ} {K : Divisor X} {S : Mori.PrimeDivisor X}
    {B : RDivisor X} {A₀ : QDivisor X} (D : NonvanishingPltDatum sX n K S B A₀)
    {B' : RDivisor X} {t : ℚ} (hB' : B'.support ⊆ B.support) (ht₁ : t ≤ 1)
    (hB'B : DivisorWithCoeffs.supNorm (B' - B) < D.α * t)
    {Z : Scheme.{0}} [IsLocallyNoetherian Z] [IsNormal Z] {sZ : Z ⟶ Spec (.of ℂ)}
    {ψ : X.RationalMap Z}
    (hψ : RationalMap.IsLogTerminalModel sX sZ sX sZ (n + 1) K
      (Finsupp.single S 1 + D.A.toRDivisor + B' + (t : ℝ) • D.H.toRDivisor) ψ)
    {T : Mori.PrimeDivisor Z}
    (hT : Mori.RationalMap.transformDivisor ψ (Finsupp.single S (1 : ℝ)) = Finsupp.single T 1)
    {m : ℕ} (hm : 2 ≤ m)
    (hmA : ∀ P, ∃ z : ℤ, (m : ℝ) * D.A.toRDivisor P = z)
    (hmB' : ∀ P, ∃ z : ℤ, (m : ℝ) * B' P = z)
    (hAm : IsRelativelyAmple sX (D.A.toRDivisor - ((m : ℝ) * t) • D.H.toRDivisor))
    (hcart : ∃ V : Z.Opens, T.support ⊆ (V : Set Z) ∧
      Divisor.IsCartier (DivisorWithCoeffs.restrictOpen V
        (Mori.RationalMap.transformDivisor ψ (DivisorWithCoeffs.roundDown ((m : ℝ) •
          (Divisor.toRDivisor K + Finsupp.single S 1 + D.A.toRDivisor + B'))))))
    (hsec : Nontrivial (cohomologyOverField ℂ (T.idealSheaf.subschemeι ≫ sZ)
      ((Scheme.Modules.pullback T.idealSheaf.subschemeι).obj
        (Divisor.divisorialSheaf (Mori.RationalMap.transformDivisor ψ
          (DivisorWithCoeffs.roundDown ((m : ℝ) •
            (Divisor.toRDivisor K + Finsupp.single S 1 + D.A.toRDivisor + B')))))) 0)) :
    (DivisorWithCoeffs.roundDown ((m : ℝ) • (Divisor.toRDivisor K + Finsupp.single S 1 +
      D.A.toRDivisor + B'))).divisorialSubmodule ⊤ ≠ ⊥ := by
  classical
  haveI hZv := hψ.isQuasiProjectiveVariety_target.toIsVariety
  haveI hZc : CompactSpace Z := QuasiCompact.compactSpace_of_compactSpace sZ
  haveI hZi : IsIntegral Z := hZv.toIsIntegral
  haveI hZf : LocallyOfFiniteType sZ := hZv.toLocallyOfFiniteType
  have hXn : IsNormalVariety ℂ sX := D.isLogSmooth.isLogPair.isNormalVariety
  haveI hXv : Mori.IsVariety ℂ sX := hXn.1
  haveI : IsIntegral X := hXv.toIsIntegral
  haveI : LocallyOfFiniteType sX := hXv.toLocallyOfFiniteType
  haveI : QuasiCompact sX := hXv.toQuasiCompact
  have hZn : IsNormalVariety ℂ sZ := ⟨hZv, inferInstance⟩
  have ht1 : (t : ℝ) ≤ 1 := by exact_mod_cast ht₁
  obtain ⟨ht0, hB'01⟩ := coeff_B'_aux D hB' ht1 hB'B
  have hα := D.α_pos
  have hB'Bα : DivisorWithCoeffs.supNorm (B' - B) < D.α :=
    lt_of_lt_of_le hB'B (by nlinarith)
  have hHamp : IsRelativelyAmple sX ((t : ℝ) • D.H.toRDivisor) :=
    Helpers_lem_bqp_pl_flip_from_rational.isRelativelyAmple_smul' D.isRelativelyAmple_H ht0
  have hP0 : IsRelativelyAmple sX (B' - B' + ((t : ℝ) - 0) • D.H.toRDivisor) := by
    simpa using hHamp
  have hneg := isNegative_of_isLogTerminalModel D hψ (B'' := B') (t'' := 0) hP0
  obtain ⟨hplt0, hrd0⟩ := isPurelyLogTerminal_transformDivisor_of_isLogTerminalModel D hB' hB'B
    hψ hB' hB'Bα le_rfl zero_le_one hP0
  have hZp : Mori.IsProjectiveVariety ℂ sZ :=
    (isProjectiveVariety_iff_isProjective' ℂ sZ).2
      ⟨hZv, hneg.isBirationalContractionOver.isGrothendieckProjective_target⟩
  obtain ⟨BQ, hBQ⟩ : ∃ BQ : QDivisor X, BQ.toRDivisor = B' := by
    refine ⟨Finsupp.mapRange (fun r : ℝ => if h : ∃ q : ℚ, (q : ℝ) = r then h.choose else 0)
      (by simp) B', ?_⟩
    refine DivisorWithCoeffs.ext' fun P => ?_
    have hP : ∃ q : ℚ, (q : ℝ) = B' P := by
      obtain ⟨z, hz⟩ := hmB' P
      refine ⟨(z : ℚ) / m, ?_⟩
      have : (m : ℝ) ≠ 0 := by
        have : (2 : ℝ) ≤ m := by exact_mod_cast hm
        linarith
      push_cast
      field_simp
      linarith
    rw [QDivisor.coeff_toRDivisor]
    change (((Finsupp.mapRange _ _ B') P : ℚ) : ℝ) = B' P
    rw [Finsupp.mapRange_apply, dif_pos hP]
    exact hP.choose_spec
  have hA0 : 0 ≤ D.A := Finsupp.le_def.2 fun P => by
    rw [Finsupp.coe_zero, Pi.zero_apply]
    have h := coeff_inv_smul_toQDivisor_aux D.a D.A' P
    change 0 ≤ D.A.coeff P
    rw [D.A_eq, h]
    rcases D.coeff_A' P with h0 | h1
    · rw [h0]; simp
    · rw [h1]; simp
  have hBQ0 : 0 ≤ BQ := Finsupp.le_def.2 fun P => by
    rw [Finsupp.coe_zero, Pi.zero_apply]
    have h := (hB'01 P).1
    rw [← hBQ] at h
    have h2 : (0 : ℝ) ≤ ((BQ P : ℚ) : ℝ) := h
    exact_mod_cast h2
  set KZ : Divisor Z := Mori.RationalMap.transformDivisor ψ K with hKZ
  set AZ : QDivisor Z := Mori.RationalMap.transformDivisor ψ D.A with hAZdef
  set HZ : QDivisor Z := Mori.RationalMap.transformDivisor ψ D.H with hHZdef
  set BZ : QDivisor Z := Mori.RationalMap.transformDivisor ψ BQ with hBZdef
  have hAZ : Mori.RationalMap.transformDivisor ψ D.A.toRDivisor = AZ.toRDivisor :=
    transformDivisor_toRDivisor_Q ψ D.A
  have hHZ : Mori.RationalMap.transformDivisor ψ D.H.toRDivisor = HZ.toRDivisor :=
    transformDivisor_toRDivisor_Q ψ D.H
  have hBZ : Mori.RationalMap.transformDivisor ψ B' = BZ.toRDivisor := by
    rw [← hBQ]; exact transformDivisor_toRDivisor_Q ψ BQ
  have hKZR : Mori.RationalMap.transformDivisor ψ (Divisor.toRDivisor K) =
      Divisor.toRDivisor KZ := transformDivisor_toRDivisor_Z ψ K
  have hAZ0 : 0 ≤ AZ := Mori.RationalMap.transformDivisor_nonneg ψ hA0
  have hBZ0 : 0 ≤ BZ := Mori.RationalMap.transformDivisor_nonneg ψ hBQ0
  set Δ : RDivisor Z := Finsupp.single T 1 + AZ.toRDivisor + BZ.toRDivisor with hΔdef
  have hΔ : Mori.RationalMap.transformDivisor ψ
      (Finsupp.single S 1 + D.A.toRDivisor + B' + (0 : ℝ) • D.H.toRDivisor) = Δ := by
    simp only [map_add, zero_smul, map_zero, add_zero, hT, hAZ, hBZ, hΔdef]
  have hplt : IsPurelyLogTerminal sZ Δ := by
    rw [← hΔ]; exact hplt0
  have hsingle : ∀ (Y : Scheme.{0}) (Q : Mori.PrimeDivisor Y),
      Divisor.toRDivisor (Finsupp.single Q (1 : ℤ)) = Finsupp.single Q (1 : ℝ) := fun Y Q => by
    have h : Divisor.toRDivisor (Finsupp.single Q (1 : ℤ)) =
        Finsupp.single Q (((1 : ℤ) : ℝ)) := by
      rw [Divisor.toRDivisor]
      rw [DivisorWithCoeffs.mapCoeffsAddMonoidHom_apply]
      exact Finsupp.mapRange_single
    rw [h]
    simp
  have hTZ : Mori.RationalMap.transformDivisor ψ (Finsupp.single S (1 : ℤ)) =
      Finsupp.single T 1 := by
    apply toRDivisor_injective_aux
    rw [← transformDivisor_toRDivisor_Z, hsingle, hT, hsingle]
  have hS : DivisorWithCoeffs.roundDown Δ = Finsupp.single T 1 := by
    rw [← hΔ, hrd0, hTZ]
  set E0 : RDivisor X := (m : ℝ) • (Divisor.toRDivisor K + Finsupp.single S 1 +
    D.A.toRDivisor + B') with hE0
  have hE0int : ∀ P, ∃ z : ℤ, E0 P = z := by
    intro P
    obtain ⟨a, ha⟩ := hmA P
    obtain ⟨b, hb⟩ := hmB' P
    refine ⟨(m : ℤ) * K P + (if S = P then (m : ℤ) else 0) + a + b, ?_⟩
    have e : E0 P = (m : ℝ) * (K P : ℝ) + (m : ℝ) *
        (Finsupp.single S (1 : ℝ) : RDivisor X) P + (m : ℝ) * D.A.toRDivisor P +
        (m : ℝ) * B' P := by
      simp only [hE0, Finsupp.smul_apply, Finsupp.add_apply, smul_eq_mul]
      change (m : ℝ) * (((K P : ℤ) : ℝ) + _ + _ + _) = _
      ring
    rw [e, ha, hb, Finsupp.single_apply]
    split_ifs <;> push_cast <;> ring
  have hE0R : Divisor.toRDivisor (DivisorWithCoeffs.roundDown E0) = E0 :=
    toRDivisor_roundDown_of_integral E0 hE0int
  set L : Divisor Z := Mori.RationalMap.transformDivisor ψ (DivisorWithCoeffs.roundDown E0)
    with hLdef
  have hψD0 : Mori.RationalMap.transformDivisor ψ (Divisor.toRDivisor K + Finsupp.single S 1 +
      D.A.toRDivisor + B') = Divisor.toRDivisor KZ + Δ := by
    simp only [map_add, hKZR, hT, hAZ, hBZ, hΔdef]
    abel
  have hL : Divisor.toRDivisor L = (m : ℝ) • (Divisor.toRDivisor KZ + Δ) := by
    rw [hLdef, ← transformDivisor_toRDivisor_Z, hE0R, hE0, transformDivisor_smul_aux, hψD0]
  obtain ⟨G, hG0, hklt, hAH⟩ := exists_isKawamataLogTerminal_and_qLinearlyEquivalent D hB' ht1
    hB'B hψ (m := m) (by omega) hAm
  have hklt' : IsKawamataLogTerminal sZ (n + 1) KZ (QDivisor.toRDivisor (G + BZ)) := by
    rw [map_add, ← hBZ]; exact hklt
  have hnefeq : Mori.RationalMap.transformDivisor ψ (Divisor.toRDivisor K +
      (Finsupp.single S 1 + D.A.toRDivisor + B' + (t : ℝ) • D.H.toRDivisor)) =
      Divisor.toRDivisor KZ + Δ + QDivisor.toRDivisor ((t : ℚ) • HZ) := by
    rw [toRDivisor_smul_aux]
    simp only [map_add, hKZR, hT, hAZ, hBZ, hΔdef, transformDivisor_smul_aux, hHZ]
    abel
  have hnef : IsRelativelyNef ℂ sZ sZ (Divisor.toRDivisor KZ + Δ +
      QDivisor.toRDivisor ((t : ℚ) • HZ)) := by
    rw [← hnefeq]; exact hψ.isRelativelyNef
  have hbigX := isBigOver_add D hB' ht0 hB'B
  have hbig : (Divisor.toRDivisor KZ + Δ + QDivisor.toRDivisor ((t : ℚ) • HZ)).IsBigOver sZ := by
    rw [← hnefeq]
    exact (RationalMap.IsNonPositive.isBigOver_iff hXn hZn
      (isNonPositive_of_isNegative hψ.isNegative)).1 hbigX
  obtain ⟨V, hTV, hVc⟩ := hcart
  have hLO : ∀ x ∈ V, ∃ U : Z.Opens, x ∈ U ∧ ∃ φ : (RationalFunctions Z)ˣ,
      L.IsLocalEquation U φ := fun x hx => exists_isLocalEquation_of_isCartier_restrictOpen hVc hx
  have hsecZ := IsPurelyLogTerminal.nontrivial_cohomologyOverField_zero_divisorialSheaf
    (X := Z) (sX := sZ) hZp hψ.isQFactorial_target (n := n + 1) (K := KZ) (S := T)
    (A := AZ) (B := BZ) (G := G) (H := HZ) hΔdef hAZ0 hBZ0 hplt hS (m := m) (by omega)
    (L := L) hL (O := V) hTV hLO hsec hG0 hklt' hAH hnef hbig
  have hD0 : Divisor.toRDivisor K + (Finsupp.single S 1 + D.A.toRDivisor + B' +
      (0 : ℝ) • D.H.toRDivisor) = Divisor.toRDivisor K + Finsupp.single S 1 +
      D.A.toRDivisor + B' := by
    rw [zero_smul, add_zero, add_assoc, add_assoc, add_assoc]
  have hnp := isNonPositive_of_isNegative hneg
  rw [hD0] at hnp
  refine divisorialSubmodule_ne_bot_of_isNonPositive hXn hZn hnp m ?_ hsecZ
  rw [hψD0, ← hL, roundDown_toRDivisor_aux]

end MMP.BCHM.NonvanishingPltDatum
