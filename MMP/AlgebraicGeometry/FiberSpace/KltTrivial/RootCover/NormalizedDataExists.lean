module
public import Mathlib
public import MMP.Attr
public import MMP.AlgebraicGeometry.CanonicalBundleFormula.KltTrivialFibration
public import MMP.AlgebraicGeometry.FiberSpace.KltTrivial.RootCover.NormalizedData
public import MMP.AlgebraicGeometry.FiberSpace.VerticalPrincipalDivisor
public import MMP.AlgebraicGeometry.Divisor.PrincipalDivisorPullbackDominant
public import MMP.AlgebraicGeometry.Singularities.Adjunction.SmoothDivisorResidueRestriction

/-!
# Normalized data exist

This file proves that every klt-trivial fibration `f : (X, B) → Y` with data `(r, φ, D)`
(`IsKltTrivialFibration`) admits normalized data (`IsNormalizedData`). The integers `m` for which
some `γ ∈ K(X)^×` makes `(m/r) div_X(φ) + div_X(γ)` vertical over `Y` form a subgroup `bℤ` of `ℤ`
containing `r`, and there exist `γ ∈ K(X)^×` and `θ ∈ K(Y)^×` such that
`(b, γ, D - (1/r) div_Y(θ))` is normalized data for `f`.

## Main results

* `IsKltTrivialFibration.exists_isNormalizedData`: a klt-trivial fibration with data `(r, φ, D)`
  admits normalized data `(b, γ, D - (1/r) div_Y(θ))` for some `b ∣ r` with `1 ≤ b`,
  `γ ∈ K(X)^×` and `θ ∈ K(Y)^×`.

## Implementation notes

`IsKltTrivialFibration` is defined over an arbitrary field `k`, whereas [Ambro2004] works over `ℂ`.
The principal divisor `div_Y(θ)` of `θ ∈ K(Y)^×` requires `Y` to be quasi-compact, which
`IsKltTrivialFibration.exists_isNormalizedData` assumes as `[CompactSpace Y]`; a variety over `k`
is of finite type, hence quasi-compact.

## References

* [F. Ambro, *Shokurov's boundary property*][Ambro2004], §2
-/

@[expose] public section

universe u

open CategoryTheory AlgebraicGeometry

namespace MMP.Flips

open MMP.Mori

section Vertical

variable {Z S : Scheme.{u}} {g : Z ⟶ S}

private theorem isVertical_mono {R R' : Type*} [Zero R] [Zero R'] {D : DivisorWithCoeffs R Z}
    {D' : DivisorWithCoeffs R' Z} (h : D'.support ⊆ D.support)
    (hD : DivisorWithCoeffs.IsVertical g D) : DivisorWithCoeffs.IsVertical g D' :=
  fun Q hQ => hD Q (h hQ)

private theorem isVertical_zero {R : Type*} [Zero R] :
    DivisorWithCoeffs.IsVertical g (0 : DivisorWithCoeffs R Z) :=
  fun Q hQ => by simp at hQ

private theorem isVertical_add {D D' : QDivisor Z} (h : DivisorWithCoeffs.IsVertical g D)
    (h' : DivisorWithCoeffs.IsVertical g D') : DivisorWithCoeffs.IsVertical g (D + D') :=
  fun Q hQ => by
    classical
    rcases Finset.mem_union.1 (Finsupp.support_add hQ) with h1 | h1
    exacts [h Q h1, h' Q h1]

private theorem isVertical_neg {D : QDivisor Z} (h : DivisorWithCoeffs.IsVertical g D) :
    DivisorWithCoeffs.IsVertical g (-D) :=
  fun Q hQ => h Q (by simpa using hQ)

private theorem isVertical_smul {D : QDivisor Z} (c : ℚ) (h : DivisorWithCoeffs.IsVertical g D) :
    DivisorWithCoeffs.IsVertical g (c • D) :=
  isVertical_mono (fun Q hQ => Finsupp.support_smul hQ) h

private theorem isVertical_of_toQDivisor {D : Divisor Z}
    (h : DivisorWithCoeffs.IsVertical g (Divisor.toQDivisor D)) :
    DivisorWithCoeffs.IsVertical g D :=
  fun Q hQ => h Q (by
    rw [Finsupp.mem_support_iff] at hQ ⊢
    rw [← DivisorWithCoeffs.coeff, Divisor.coeff_toQDivisor]
    exact_mod_cast hQ)

end Vertical

section Pullback

variable {X Y : Scheme.{u}} [IsIntegral X] [IsLocallyNoetherian X] [IsNormal X] [CompactSpace X]
  [IsLocallyNoetherian Y] [IsNormal Y] {f : X ⟶ Y} [IsDominant f]

private theorem notMem_supp_of_isDominant {R : Type*} [Zero R] (D : DivisorWithCoeffs R Y)
    (Z : irreducibleComponents X) : f (componentGenericPoint X Z) ∉ D.supp := by
  intro h
  obtain ⟨E, -, hmem⟩ := DivisorWithCoeffs.mem_supp_iff.mp h
  exact MMP.Flips.map_componentGenericPoint_notMem_supp_of_isDominant f
    (Finsupp.single E 1 : Divisor Y) Z
    (DivisorWithCoeffs.mem_supp_iff.mpr ⟨E, by simp [DivisorWithCoeffs.coeff], hmem⟩)

/-- `f^*(c B) = c f^*B` for a `ℚ`-Cartier `ℚ`-divisor `B`. -/
private theorem qsmul_isPullback {B : QDivisor Y} (hBq : B.IsQCartier)
    {hB : ∀ Z : irreducibleComponents X, f (componentGenericPoint X Z) ∉ B.supp}
    {B' : QDivisor X} (h : B.IsPullback f hB B') (c : ℚ) :
    (c • B).IsPullback f (fun Z => notMem_supp_of_isDominant _ Z) (c • B') := by
  classical
  obtain ⟨n, hn, A₀, hA₀, hA₀c⟩ := hBq.exists_pos
  obtain ⟨A₀', hA₀', p₀⟩ := h n hn A₀ hA₀ hA₀c
  intro m hm A hA hAc
  have hn' : (n : ℤ) ≠ 0 := by exact_mod_cast hn.ne'
  have hm' : (m : ℤ) ≠ 0 := by exact_mod_cast hm.ne'
  obtain ⟨A', pA⟩ := Divisor.IsCartier.exists_isPullback (f := f) hAc
    (fun Z => notMem_supp_of_isDominant A Z)
  refine ⟨A', ?_, pA⟩
  set p : ℤ := c.num
  set q : ℤ := (c.den : ℤ)
  have hqc : (q : ℚ) * c = p := by
    simp only [p, q]; push_cast; rw [mul_comm]; exact Rat.mul_den_eq_num c
  have hq0 : (q : ℚ) ≠ 0 := by simp only [q]; exact_mod_cast c.den_nz
  have key : (n * q) • A = (m * p) • A₀ := by
    apply Divisor.toQDivisor_injective
    simp only [map_zsmul, hA, hA₀]
    ext E
    simp only [DivisorWithCoeffs.coeff_smul, smul_eq_mul, zsmul_eq_mul]
    push_cast
    rw [← hqc]; ring
  have h1 := pA.zsmul hAc (n * q) (fun Z => notMem_supp_of_isDominant _ Z)
  have h2 := (p₀.zsmul hA₀c (m * p) (fun Z => notMem_supp_of_isDominant _ Z)).of_eq key.symm
    (hB₂ := fun Z => notMem_supp_of_isDominant _ Z)
  have h3 : (n * q) • A' = (m * p) • A₀' := h1.eq (hAc.zsmul _) h2
  have h4 := congrArg Divisor.toQDivisor h3
  simp only [map_zsmul, hA₀'] at h4
  ext E
  have h5 := congrArg (fun G : QDivisor X => G.coeff E) h4
  simp only [DivisorWithCoeffs.coeff_smul, zsmul_eq_mul, smul_eq_mul] at h5 ⊢
  push_cast at h5
  have hnq : (n : ℚ) * q ≠ 0 := mul_ne_zero (by exact_mod_cast hn') hq0
  apply mul_left_cancel₀ hnq
  rw [← hqc] at h5
  linear_combination h5

omit [IsIntegral X] [IsLocallyNoetherian X] [IsNormal X] [CompactSpace X] [IsDominant f] in
private theorem isQCartier_qsmul_toQDivisor {P : Divisor Y} (hP : P.IsCartier) (c : ℚ) :
    (c • Divisor.toQDivisor P).IsQCartier := by
  refine ⟨(c.den : ℤ), by exact_mod_cast c.den_nz, c.num • P, ?_, hP.zsmul _⟩
  rw [map_zsmul]
  ext E
  simp only [DivisorWithCoeffs.coeff_smul, zsmul_eq_mul, smul_eq_mul]
  have := Rat.mul_den_eq_num c
  push_cast
  rw [← this]
  ring

omit [IsIntegral X] [IsLocallyNoetherian X] [IsNormal X] [CompactSpace X] [IsDominant f] in
private theorem isQCartier_add_qsmul_toQDivisor {D : QDivisor Y} (hD : D.IsQCartier)
    {P : Divisor Y} (hP : P.IsCartier) (c : ℚ) :
    (D + c • Divisor.toQDivisor P).IsQCartier := by
  obtain ⟨m, hm, A, hA, hAc⟩ := hD.exists_pos
  have hm' : (m : ℤ) ≠ 0 := by exact_mod_cast hm.ne'
  refine ⟨(m : ℤ) * c.den, mul_ne_zero hm' (by exact_mod_cast c.den_nz),
    (c.den : ℤ) • A + ((m : ℤ) * c.num) • P, ?_, (hAc.zsmul _).add (hP.zsmul _)⟩
  rw [map_add, map_zsmul, map_zsmul, hA, smul_add]
  ext E
  simp only [DivisorWithCoeffs.coeff_add, DivisorWithCoeffs.coeff_smul, zsmul_eq_mul,
    smul_eq_mul]
  have := Rat.mul_den_eq_num c
  push_cast
  rw [← this]
  ring

/-- The pull-back `f^*θ` of a unit of the rational functions of `Y`, as a unit of the rational
functions of `X`. -/
private noncomputable def pullbackUnit (f : X ⟶ Y) [IsIntegral X] [IsIntegral Y] [IsDominant f]
    (θ : (RationalFunctions Y)ˣ) : (RationalFunctions X)ˣ :=
  Units.map ((rationalFunctionsEquivFunctionField X).symm.toRingHom.comp
    ((functionFieldMap f).comp (rationalFunctionsEquivFunctionField Y).toRingHom)).toMonoidHom θ

private theorem isPullback_add_qsmul_principal [IsIntegral Y] [CompactSpace Y] {D : QDivisor Y}
    {E : QDivisor X}
    {hD : ∀ Z : irreducibleComponents X, f (componentGenericPoint X Z) ∉ D.supp}
    (hDq : D.IsQCartier) (hDE : D.IsPullback f hD E) (θ : (RationalFunctions Y)ˣ) (c : ℚ) :
    (D + c • Divisor.toQDivisor (principalDivisor θ)).IsPullback f
      (fun Z => notMem_supp_of_isDominant _ Z)
      (E + c • Divisor.toQDivisor (principalDivisor (pullbackUnit f θ))) := by
  have hθ := Divisor.isPullback_principalDivisor_functionFieldMap f θ
  have hc := Divisor.isCartier_principalDivisor θ
  have pT := QDivisor.isPullback_toQDivisor hc (fun Z => notMem_supp_of_isDominant _ Z) hθ
  have pq := qsmul_isPullback (QDivisor.isQCartier_toQDivisor hc) pT c
  exact QDivisor.IsPullback.add hDq (isQCartier_qsmul_toQDivisor hc c) hDE pq
    (fun Z => notMem_supp_of_isDominant _ Z)

end Pullback

section Generator

variable {X Y : Scheme.{u}} [IsLocallyNoetherian X] [CompactSpace X] [IsNormal X]

private theorem principalDivisor_pow_nat (γ : (RationalFunctions X)ˣ) (q : ℕ) :
    principalDivisor (γ ^ q) = q • principalDivisor γ := by
  induction q with
  | zero => simp [Mori.principalDivisor_one]
  | succ q ih => rw [pow_succ, Mori.principalDivisor_mul, ih, succ_nsmul]

/-- The integers `m` for which `(m/r) div φ + div γ` is vertical for some `γ` form the subgroup
`bℤ`, where `b` divides `r`. -/
private theorem exists_generator (f : X ⟶ Y) {r : ℕ} (hr : 0 < r) (φ : (RationalFunctions X)ˣ) :
    ∃ b : ℕ, 0 < b ∧ b ∣ r ∧ ∀ m : ℤ, (∃ γ : (RationalFunctions X)ˣ,
      DivisorWithCoeffs.IsVertical f (((m : ℚ) / r) • Divisor.toQDivisor (principalDivisor φ) +
        Divisor.toQDivisor (principalDivisor γ))) ↔ (b : ℤ) ∣ m := by
  let I : AddSubgroup ℤ :=
    { carrier := {m | ∃ γ : (RationalFunctions X)ˣ, DivisorWithCoeffs.IsVertical f
        (((m : ℚ) / r) • Divisor.toQDivisor (principalDivisor φ) +
          Divisor.toQDivisor (principalDivisor γ))}
      zero_mem' := ⟨1, by simpa [Mori.principalDivisor_one] using isVertical_zero⟩
      add_mem' := by
        rintro m m' ⟨γ, hγ⟩ ⟨γ', hγ'⟩
        refine ⟨γ * γ', ?_⟩
        have := isVertical_add hγ hγ'
        convert this using 1
        rw [Mori.principalDivisor_mul, map_add]
        push_cast
        module
      neg_mem' := by
        rintro m ⟨γ, hγ⟩
        refine ⟨γ⁻¹, ?_⟩
        have := isVertical_neg hγ
        convert this using 1
        rw [Mori.principalDivisor_inv, map_neg]
        push_cast
        module }
  have hrI : (r : ℤ) ∈ I := ⟨φ⁻¹, by
    have : (((r : ℤ) : ℚ) / r) • Divisor.toQDivisor (principalDivisor φ) +
        Divisor.toQDivisor (principalDivisor φ⁻¹) = 0 := by
      rw [Mori.principalDivisor_inv, map_neg]
      push_cast
      rw [div_self (by positivity), one_smul, add_neg_cancel]
    rw [this]
    exact isVertical_zero⟩
  obtain ⟨g, hg⟩ := (AddSubgroup.isAddCyclic_iff_exists_zmultiples_eq_top I).1
    (Int.subgroup_cyclic I)
  have hmem : ∀ m : ℤ, m ∈ I ↔ g ∣ m := fun m => by
    rw [← hg]; exact Int.mem_zmultiples_iff
  have hgr : g ∣ (r : ℤ) := (hmem r).1 hrI
  have hg0 : g ≠ 0 := by
    rintro rfl
    exact hr.ne' (by exact_mod_cast (zero_dvd_iff.1 hgr))
  refine ⟨g.natAbs, Int.natAbs_pos.2 hg0, ?_, fun m => (hmem m).trans Int.natAbs_dvd.symm⟩
  have := Int.natAbs_dvd_natAbs.2 hgr
  simpa using this

end Generator

/-- A klt-trivial fibration `f : (X, B) → Y` with data `(r, φ, D)` admits normalized data
`(b, γ, D - (1/r) div_Y(θ))` with `1 ≤ b`, `b ∣ r`, `γ ∈ K(X)^×` and `θ ∈ K(Y)^×`. -/
@[mmp "lem_msp_normalized_data_exist"]
public theorem IsKltTrivialFibration.exists_isNormalizedData {k : Type u} [Field k]
    {X : Scheme.{u}} {sX : X ⟶ Spec (.of k)} [IsIntegral X] [IsLocallyNoetherian X]
    [IsNormal X] [CompactSpace X] [LocallyOfFiniteType sX]
    {Y : Scheme.{u}} {sY : Y ⟶ Spec (.of k)} [IsIntegral Y] [IsLocallyNoetherian Y] [IsNormal Y]
    [CompactSpace Y] {f : X ⟶ Y} [IsDominant f] {n : ℕ} {Ω : RationalPluriForms sX n 1}
    {B : QDivisor X} {r : ℕ} {φ : (RationalFunctions X)ˣ} {D : QDivisor Y}
    (h : IsKltTrivialFibration sX sY f n Ω B r φ D) :
    ∃ b : ℕ, 1 ≤ b ∧ b ∣ r ∧ ∃ (γ : (RationalFunctions X)ˣ) (θ : (RationalFunctions Y)ˣ),
      IsKltTrivialFibration sX sY f n Ω B b γ
          (D - (r : ℚ)⁻¹ • Divisor.toQDivisor (principalDivisor θ)) ∧
        IsNormalizedData f b γ := by
  classical
  unfold IsKltTrivialFibration at h
  obtain ⟨hc, hnX, hnY, hΩ, hcan, hKB, hr, hDq, ⟨hD, hpb⟩, hdisc, hfin⟩ := h
  obtain ⟨b, hb0, hbr, hI⟩ := exists_generator f hr φ
  obtain ⟨q, hq⟩ := hbr
  have hq0 : 0 < q := Nat.pos_of_ne_zero (by rintro rfl; omega)
  have hrq : (r : ℚ) = b * q := by exact_mod_cast hq
  have hb' : (b : ℚ) ≠ 0 := by exact_mod_cast hb0.ne'
  have hq' : (q : ℚ) ≠ 0 := by exact_mod_cast hq0.ne'
  obtain ⟨γ₀, hN⟩ := (hI b).2 dvd_rfl
  have hϑq : Divisor.toQDivisor (principalDivisor (φ * γ₀ ^ q)) =
      (q : ℚ) • ((((b : ℤ) : ℚ) / r) • Divisor.toQDivisor (principalDivisor φ) +
        Divisor.toQDivisor (principalDivisor γ₀)) := by
    rw [Mori.principalDivisor_mul, principalDivisor_pow_nat, map_add, map_nsmul,
      ← Nat.cast_smul_eq_nsmul ℚ, hrq]
    push_cast
    match_scalars
    · field_simp
    · simp
  have hv : (principalDivisor (φ * γ₀ ^ q)).IsVertical f := by
    refine isVertical_of_toQDivisor ?_
    rw [hϑq]
    exact isVertical_smul _ hN
  obtain ⟨θ, hθ⟩ := MMP.Mori.exists_functionFieldMap_eq_of_isVertical_principalDivisor f
    hc.isIso_app (Units.map (rationalFunctionsEquivFunctionField X).toMonoidHom (φ * γ₀ ^ q)) (by
      have e : Units.map (rationalFunctionsEquivFunctionField X).symm.toMonoidHom
          (Units.map (rationalFunctionsEquivFunctionField X).toMonoidHom (φ * γ₀ ^ q)) =
          φ * γ₀ ^ q := Units.ext (by simp)
      rw [e]
      exact hv)
  set θ' : (RationalFunctions Y)ˣ :=
    Units.map (rationalFunctionsEquivFunctionField Y).symm.toMonoidHom θ with hθ'def
  have hθ' : pullbackUnit f θ' = φ * γ₀ ^ q := by
    apply Units.ext
    have e1 : (rationalFunctionsEquivFunctionField Y) (θ' : RationalFunctions Y) =
        (θ : Y.functionField) := by simp [θ']
    change (rationalFunctionsEquivFunctionField X).symm
      (functionFieldMap f ((rationalFunctionsEquivFunctionField Y) (θ' : RationalFunctions Y))) = _
    rw [e1, hθ]
    simp
  refine ⟨b, hb0, ⟨q, hq⟩, γ₀⁻¹, θ', ?_, ?_⟩
  · unfold IsKltTrivialFibration
    refine ⟨hc, hnX, hnY, hΩ, hcan, hKB, hb0, ?_, ?_, hdisc, hfin⟩
    · rw [sub_eq_add_neg, ← neg_smul]
      exact isQCartier_add_qsmul_toQDivisor hDq (Divisor.isCartier_principalDivisor θ') _
    · have e1 : D - (r : ℚ)⁻¹ • Divisor.toQDivisor (principalDivisor θ') =
          D + (-(r : ℚ)⁻¹) • Divisor.toQDivisor (principalDivisor θ') := by
        rw [sub_eq_add_neg, neg_smul]
      have e2 : Divisor.toQDivisor (divisorOfForm Ω) + B +
          (r : ℚ)⁻¹ • Divisor.toQDivisor (principalDivisor φ) +
          (-(r : ℚ)⁻¹) • Divisor.toQDivisor (principalDivisor (pullbackUnit f θ')) =
          Divisor.toQDivisor (divisorOfForm Ω) + B +
          (b : ℚ)⁻¹ • Divisor.toQDivisor (principalDivisor γ₀⁻¹) := by
        rw [hθ', Mori.principalDivisor_mul, principalDivisor_pow_nat, Mori.principalDivisor_inv, map_add,
          map_neg, map_nsmul, ← Nat.cast_smul_eq_nsmul ℚ, hrq]
        push_cast
        match_scalars <;> (try simp) <;> (try field_simp) <;> (try ring)
      have := isPullback_add_qsmul_principal hDq hpb θ' (-(r : ℚ)⁻¹)
      rw [e2] at this
      rw [e1]
      exact ⟨fun Z => notMem_supp_of_isDominant _ Z, this⟩
  · intro m hm0 hmb γ' hvert
    have hv2 := isVertical_add hvert (isVertical_smul ((m : ℚ) / b) hN)
    have hmI : ∃ γ : (RationalFunctions X)ˣ, DivisorWithCoeffs.IsVertical f
        ((((m : ℤ) : ℚ) / r) • Divisor.toQDivisor (principalDivisor φ) +
          Divisor.toQDivisor (principalDivisor γ)) := by
      refine ⟨γ', ?_⟩
      convert hv2 using 1
      rw [Mori.principalDivisor_inv, map_neg, hrq]
      push_cast
      match_scalars <;> (try simp) <;> (try field_simp) <;> (try ring)
    have hdvd := (hI m).1 hmI
    have := Nat.le_of_dvd hm0 (Int.natCast_dvd_natCast.1 hdvd)
    omega

end MMP.Flips
