module
public import MMP.AlgebraicGeometry.MMP.Flip.FlipOfPair
public import MMP.AlgebraicGeometry.Divisor.QFactorialRCartier
public import MMP.AlgebraicGeometry.MMP.Contraction.PicardNumberOneDescent
public import MMP.AlgebraicGeometry.Divisor.Birational.SmallContractionTransport

/-!
# A flip for one adjoint divisor is a flip for every anti-ample adjoint divisor

Let `f : X ⟶ Z` be a projective small birational contraction of normal projective varieties with
`X` `ℚ`-factorial and `ρ(X/Z) = 1`, let `(X, Δ)` be log canonical with `-(K_X + Δ)` `f`-ample, and
suppose some `(X, Δ₀)` is Kawamata log terminal. If `(f⁺, g)`, with `f⁺ : X⁺ ⟶ Z` projective, is a
`(K_X + Δ')`-flip of `f` for some `ℝ`-divisor `Δ'` with `-(K_X + Δ')` `f`-ample, then `f` is a
flipping contraction of `(X, Δ)` and `(f⁺, g)` is a `(K_X + Δ)`-flip of `f`.

Since `ρ(X/Z) = 1`, there is `λ > 0` such that `K_X + Δ - λ(K_X + Δ')` is numerically `f`-trivial,
so `K_X + Δ - λ(K_X + Δ')` equals the pull-back `f^* D` of an `ℝ`-Cartier divisor `D` on `Z` up to
principal divisors. Hence `g_*(K_X + Δ) - λ g_*(K_X + Δ')` equals `(f⁺)^* D` up to principal
divisors and is numerically `f⁺`-trivial, so `g_*(K_X + Δ)` is `ℝ`-Cartier and `f⁺`-ample.

## Main results

* `Flips.IsFlip.isFlipOfPair`: a `(K + Δ')`-flip of `f` is a flip of the flipping contraction `f`
  of `(X, Δ)`.

## Implementation notes

The canonical divisor `K` (of dimension `n`) is shared by the log canonical pair `(X, Δ)`, the
Kawamata log terminal pair `(X, Δ₀)` and the flip `(f⁺, g)`, as in `BCHM.IsFlipOfPair`. The
projectivity of `X` and `Z` is `Mori.IsProjectiveSetting`, which places the varieties over an
algebraically closed field of characteristic zero, whereas [BCHM] works over `ℂ`. The conditions
that `f` is a small birational contraction, that `Z` and `X⁺` are normal varieties, and that
`-(K_X + Δ')` is `f`-ample are fields of `Flips.IsFlip` rather than hypotheses of
`Flips.IsFlip.isFlipOfPair`.

## References

* [C. Birkar, P. Cascini, C. Hacon, J. McKernan, *Existence of minimal models for varieties of
  log general type*][BCHM]
-/

open CategoryTheory AlgebraicGeometry

namespace MMP.Flips

open MMP.Mori

section Numerics

variable {k : Type} [Field k] {X Z : Scheme.{0}} {sX : X ⟶ Spec (.of k)} {f : X ⟶ Z}

private theorem rank_eq_one_aux (hρ : relativePicardNumber sX f = 1) :
    Module.rank ℝ (RelativeNumericalDivisorClasses sX f) = 1 := by
  have h : (Module.rank ℝ (RelativeNumericalDivisorClasses sX f)).toENat = 1 := hρ
  have hlt : Module.rank ℝ (RelativeNumericalDivisorClasses sX f) < Cardinal.aleph0 := by
    by_contra hge
    rw [not_lt] at hge
    have := Cardinal.toENat_eq_top.mpr hge
    rw [h] at this
    exact ENat.one_ne_top this
  obtain ⟨n, hn⟩ := Cardinal.lt_aleph0.mp hlt
  rw [hn] at h ⊢
  simp at h
  simp [h]

private theorem exists_isContractedBy_aux
    (hρ : relativePicardNumber sX f = 1) : ∃ C : ProperCurve sX, C.IsContractedBy f := by
  by_contra h
  push Not at h
  have hr := rank_eq_one_aux hρ
  have htop : relativeNumericallyTrivialDivisors sX f = ⊤ := by
    rw [eq_top_iff]
    intro D _
    rw [mem_relativeNumericallyTrivialDivisors]
    intro C hC
    exact absurd hC (h C)
  have : Subsingleton (RelativeNumericalDivisorClasses sX f) :=
    Submodule.Quotient.subsingleton_iff.mpr htop
  rw [rank_subsingleton'] at hr
  exact zero_ne_one hr

private theorem exists_eq_mul_aux
    (hρ : relativePicardNumber sX f = 1) {δ : KCartierDivisor ℝ X} {C₀ : ProperCurve sX}
    (hC₀ : C₀.IsContractedBy f) (hδ : (C₀.cycle ℝ).intersectionNumber δ ≠ 0)
    (M : KCartierDivisor ℝ X) :
    ∃ c : ℝ, ∀ C : ProperCurve sX, C.IsContractedBy f →
      (C.cycle ℝ).intersectionNumber M = c * (C.cycle ℝ).intersectionNumber δ := by
  have hr := rank_eq_one_aux hρ
  have hfin : Module.finrank ℝ (RelativeNumericalDivisorClasses sX f) = 1 := by
    rw [Module.finrank, hr]; simp
  have hv : (Submodule.Quotient.mk δ : RelativeNumericalDivisorClasses sX f) ≠ 0 := by
    intro h
    rw [Submodule.Quotient.mk_eq_zero, mem_relativeNumericallyTrivialDivisors] at h
    exact hδ (h C₀ hC₀)
  obtain ⟨c, hc⟩ := (finrank_eq_one_iff_of_nonzero' _ hv).mp hfin (Submodule.Quotient.mk M)
  refine ⟨c, fun C hC => ?_⟩
  have h1 : M - c • δ ∈ relativeNumericallyTrivialDivisors sX f := by
    rw [← Submodule.Quotient.mk_eq_zero, Submodule.Quotient.mk_sub, Submodule.Quotient.mk_smul,
      hc, sub_self]
  rw [mem_relativeNumericallyTrivialDivisors] at h1
  have h := h1 C hC
  simp only [OneCycle.intersectionNumber, map_sub, map_smul, LinearMap.sub_apply,
    LinearMap.smul_apply, smul_eq_mul] at h ⊢
  linarith

variable [QuasiCompact sX] [IsLocallyNoetherian X] [IsNormal X]

private theorem isRIntersectionNumber_sum_aux (C : ProperCurve sX) {D : RDivisor X} {m : ℕ}
    (r : Fin m → ℝ) (L : Fin m → Divisor X) (hL : ∀ j, (L j).IsCartier)
    (hD : D = ∑ j, r j • Divisor.toRDivisor (L j)) :
    IsRIntersectionNumber k sX D r L C
      (∑ j, r j * ((L j).degreeOn k sX C.ι C.dim_le (hL j) : ℝ)) := by
  choose d hd using fun j => exists_isCartierIntersectionNumber C (L j) (hL j)
  refine ⟨hL, d, hD, hd, Finset.sum_congr rfl fun j _ => ?_⟩
  rw [(hd j).eq_degreeOn]

private theorem exists_cartierDivisor_iso_aux [CompactSpace X] [IsIntegral X] (D : Divisor X)
    (hD : D.IsCartier) :
    ∃ E : X.CartierDivisor, ∀ C : ProperCurve sX,
      (C.cycle ℝ).intersectionNumber (KCartierDivisor.ofCartier ℝ E) =
        (D.degreeOn k sX C.ι C.dim_le hD : ℝ) := by
  haveI := hD.isInvertibleModule_divisorialSheaf
  obtain ⟨E, ⟨e⟩⟩ := MMP.Fourfold.exists_nonempty_iso_cartierDivisor_sheaf D.divisorialSheaf
  refine ⟨E, fun C => ?_⟩
  rw [OneCycle.intersectionNumber_ofCartier, OneCycle.cartierDegree, OneCycle.degree_cycle]
  exact_mod_cast (degreeOn_eq_of_iso k sX C.ι C.dim_le e).symm

private theorem isRelativelyAmple_of_isRelativelyAmpleCartier_aux [CompactSpace X]
    {W : Divisor X} (hW : IsRelativelyAmpleCartier f W) : W.IsRelativelyAmple f hW.1 := by
  obtain ⟨hWc, hamp⟩ := hW
  have := hWc.isInvertibleModule_divisorialSheaf
  intro y
  obtain ⟨V, hV, hyV, -⟩ := exists_isAffineOpen_mem_and_subset (U := ⊤) (Set.mem_univ y)
  exact ⟨V, hV, hyV, hamp V hV⟩

/-- A positive combination of relatively ample Cartier divisors has positive degree on every
contracted curve. -/
private theorem sum_degreeOn_pos_aux [CompactSpace X] [IsIntegral X] {m : ℕ} (hm : 1 ≤ m)
    {r : Fin m → ℝ} (hr : ∀ j, 0 < r j) {A : Fin m → Divisor X}
    (hAc : ∀ j, (A j).IsCartier) (hA : ∀ j, IsRelativelyAmpleCartier f (A j))
    (C' : ProperCurve sX) (hC' : C'.IsContractedBy f) :
    0 < ∑ j, r j * ((A j).degreeOn k sX C'.ι C'.dim_le (hAc j) : ℝ) := by
  obtain ⟨j₀⟩ : Nonempty (Fin m) := ⟨⟨0, hm⟩⟩
  refine Finset.sum_pos (fun j _ => mul_pos (hr j) ?_) ⟨j₀, Finset.mem_univ _⟩
  haveI := (hAc j).isInvertibleModule_divisorialSheaf
  have := MMP.Threefold.Resolution.degreeOn_pos_of_isRelativelyAmple_of_isContractedBy f
    (A j).divisorialSheaf (isRelativelyAmple_of_isRelativelyAmpleCartier_aux (hA j)) C' hC'
  exact_mod_cast this

/-- If `-Q` and `-C` are `f`-ample and `ρ(X/Z) = 1`, then `C + c Q` is numerically `f`-trivial
for some `c < 0`. -/
private theorem exists_neg_isNumericallyTrivialOver_add_smul_aux [CompactSpace X] [IsIntegral X]
    (hρ : relativePicardNumber sX f = 1) {Q : RDivisor X}
    (hQ : IsRelativelyAntiAmple f Q) {C : RDivisor X} (hC : IsRelativelyAntiAmple f C) :
    ∃ c : ℝ, c < 0 ∧ IsNumericallyTrivialOver k sX f (C + c • Q) := by
  classical
  obtain ⟨m, r, A, hm, hr, hA, hQA⟩ := hQ
  obtain ⟨m₁, s', M, hm₁, hs', hMa, hCs⟩ := hC
  have hAc : ∀ j, (A j).IsCartier := fun j => (hA j).1
  have hM : ∀ i, (M i).IsCartier := fun i => (hMa i).1
  have hCM' : C = ∑ i, (-s' i) • Divisor.toRDivisor (M i) := by
    have h1 : C = -(∑ i, s' i • Divisor.toRDivisor (M i)) := by rw [← hCs, neg_neg]
    rw [h1, ← Finset.sum_neg_distrib]
    exact Finset.sum_congr rfl fun i _ => by rw [neg_smul]
  choose E hE using fun i => exists_cartierDivisor_iso_aux (sX := sX) (M i) (hM i)
  choose F hF using fun j => exists_cartierDivisor_iso_aux (sX := sX) (A j) (hAc j)
  set δC : KCartierDivisor ℝ X := ∑ i, (-s' i) • KCartierDivisor.ofCartier ℝ (E i) with hδCdef
  set δA : KCartierDivisor ℝ X := ∑ j, r j • KCartierDivisor.ofCartier ℝ (F j) with hδAdef
  have hδC : ∀ C' : ProperCurve sX, (C'.cycle ℝ).intersectionNumber δC =
      ∑ i, (-s' i) * ((M i).degreeOn k sX C'.ι C'.dim_le (hM i) : ℝ) := fun C' => by
    simp only [hδCdef, OneCycle.intersectionNumber, map_sum, map_smul, LinearMap.sum_apply,
      LinearMap.smul_apply, smul_eq_mul]
    refine Finset.sum_congr rfl fun i _ => ?_
    have h := hE i C'
    simp only [OneCycle.intersectionNumber] at h
    rw [h]
  have hδA : ∀ C' : ProperCurve sX, (C'.cycle ℝ).intersectionNumber δA =
      ∑ j, r j * ((A j).degreeOn k sX C'.ι C'.dim_le (hAc j) : ℝ) := fun C' => by
    simp only [hδAdef, OneCycle.intersectionNumber, map_sum, map_smul, LinearMap.sum_apply,
      LinearMap.smul_apply, smul_eq_mul]
    refine Finset.sum_congr rfl fun j _ => ?_
    have h := hF j C'
    simp only [OneCycle.intersectionNumber] at h
    rw [h]
  have hApos := sum_degreeOn_pos_aux (f := f) (sX := sX) hm hr hAc hA
  have hMpos := sum_degreeOn_pos_aux (f := f) (sX := sX) hm₁ hs' hM hMa
  obtain ⟨C₀, hC₀⟩ := exists_isContractedBy_aux hρ
  obtain ⟨c₀, hc₀⟩ := exists_eq_mul_aux hρ hC₀ (δ := δA)
    (by rw [hδA]; exact (hApos C₀ hC₀).ne') δC
  have hc₀neg : c₀ < 0 := by
    have h := hc₀ C₀ hC₀
    rw [hδC, hδA] at h
    have h2 : ∑ i, (-s' i) * ((M i).degreeOn k sX C₀.ι C₀.dim_le (hM i) : ℝ) =
        -∑ i, s' i * ((M i).degreeOn k sX C₀.ι C₀.dim_le (hM i) : ℝ) := by
      rw [← Finset.sum_neg_distrib]
      exact Finset.sum_congr rfl fun i _ => by ring
    rw [h2] at h
    have h3 := hApos C₀ hC₀
    have h4 := hMpos C₀ hC₀
    by_contra hnn
    push Not at hnn
    nlinarith
  refine ⟨c₀, hc₀neg, ?_⟩
  set W : RDivisor X := ∑ j, r j • Divisor.toRDivisor (A j) with hW
  have hQW : Q = -W := by rw [← hQA, neg_neg]
  have hN : C + c₀ • Q = (1 : ℝ) • C + (-c₀) • W := by
    rw [hQW]; simp
  rw [hN]
  have hx : ∀ C' : ProperCurve sX, IsRIntersectionNumber k sX ((1 : ℝ) • C + (-c₀) • W)
      (Fin.append ((1 : ℝ) • fun i => -s' i) ((-c₀) • r)) (Fin.append M A) C'
      (1 * ∑ i, (-s' i) * ((M i).degreeOn k sX C'.ι C'.dim_le (hM i) : ℝ) +
        (-c₀) * ∑ j, r j * ((A j).degreeOn k sX C'.ι C'.dim_le (hAc j) : ℝ)) := fun C' =>
    (IsRIntersectionNumber.eq_and_linear k sX C').2 C W (fun i => -s' i) M r A _ _ 1 (-c₀)
      (isRIntersectionNumber_sum_aux C' (fun i => -s' i) M hM hCM')
      (isRIntersectionNumber_sum_aux C' r A hAc rfl)
  have hcart : IsCartierCombination ((1 : ℝ) • C + (-c₀) • W) := by
    obtain ⟨hL, d, hD, -, -⟩ := hx C₀
    exact ⟨_, _, _, hL, by simp_rw [← toRDivisor_eq_mapCoeffs]; exact hD⟩
  refine ⟨hcart, ⟨0, Fin.elim0, Fin.elim0, fun j => j.elim0, by simp⟩,
    fun C' hC' m₁ r₁ L₁ x₁ m₂ r₂ L₂ x₂ h1 h2 => ?_⟩
  have h0 : IsRIntersectionNumber k sX (0 : RDivisor X) (Fin.elim0 : Fin 0 → ℝ) Fin.elim0
      C' 0 := ⟨fun j => j.elim0, Fin.elim0, by simp, fun j => j.elim0, by simp⟩
  rw [(IsRIntersectionNumber.eq_and_linear k sX C').1 _ _ _ _ _ _ _ h1 (hx C'),
    (IsRIntersectionNumber.eq_and_linear k sX C').1 _ _ _ _ _ _ _ h2 h0, ← hδC, ← hδA,
    hc₀ C' hC']
  ring

/-- The empty presentation computes `0 · C = 0`. -/
private theorem isRIntersectionNumber_zero_aux (C : ProperCurve sX) :
    IsRIntersectionNumber k sX 0 (Fin.elim0 : Fin 0 → ℝ) (Fin.elim0 : Fin 0 → Divisor X) C 0 :=
  ⟨fun j => j.elim0, Fin.elim0, by simp, fun j => j.elim0, by simp⟩

/-- Every presentation of an `ℝ`-Cartier divisor computes some value of `D · C`. -/
private theorem exists_isRIntersectionNumber_aux {D : RDivisor X} (hD : IsCartierCombination D)
    (C : ProperCurve sX) : ∃ (m : ℕ) (r : Fin m → ℝ) (L : Fin m → Divisor X) (x : ℝ),
      IsRIntersectionNumber k sX D r L C x := by
  obtain ⟨m, r, L, hL, hDeq⟩ := hD
  have hD' : D = ∑ j, r j • Divisor.toRDivisor (L j) := by
    rw [hDeq]; simp only [MMP.Flips.toRDivisor_eq_mapCoeffs]
  exact ⟨m, r, L, _, isRIntersectionNumber_sum_aux C r L hL hD'⟩

/-- `ℝ`-Cartier divisors form a real vector space. -/
private theorem isCartierCombination_add_smul_aux {D N : RDivisor X}
    (hD : IsCartierCombination D) (hN : IsCartierCombination N) (c : ℝ) :
    IsCartierCombination (D + c • N) := by
  obtain ⟨m, r, L, hL, rfl⟩ := hD
  obtain ⟨m', r', L', hL', rfl⟩ := hN
  refine ⟨m + m', Fin.append r (c • r'), Fin.append L L', fun j => ?_, ?_⟩
  · refine Fin.addCases (fun j => ?_) (fun j => ?_) j
    · simpa using hL j
    · simpa using hL' j
  · rw [Fin.sum_univ_add, Finset.smul_sum]
    simp [smul_smul]

/-- A numerically trivial divisor computes `0` on every contracted curve. -/
private theorem eq_zero_of_isNumericallyTrivialOver_aux {N : RDivisor X}
    (hN : IsNumericallyTrivialOver k sX f N) {C : ProperCurve sX} (hC : C.IsContractedBy f)
    {m : ℕ} {r : Fin m → ℝ} {L : Fin m → Divisor X} {x : ℝ}
    (hx : IsRIntersectionNumber k sX N r L C x) : x = 0 :=
  hN.2.2 C hC m r L x 0 Fin.elim0 Fin.elim0 0 hx (isRIntersectionNumber_zero_aux C)

/-- Adding a multiple of a numerically trivial divisor does not change numerical classes. -/
private theorem isNumericallyEquivalentOver_add_smul_aux {D N : RDivisor X}
    (hD : IsCartierCombination D) (hN : IsNumericallyTrivialOver k sX f N) (c : ℝ) :
    IsNumericallyEquivalentOver k sX f (D + c • N) D := by
  refine ⟨isCartierCombination_add_smul_aux hD hN.1 c, hD,
    fun C hC m₁ r₁ L₁ x₁ m₂ r₂ L₂ x₂ h₁ h₂ => ?_⟩
  obtain ⟨m₃, r₃, L₃, x₃, h₃⟩ := exists_isRIntersectionNumber_aux hN.1 C
  have h0 := eq_zero_of_isNumericallyTrivialOver_aux hN hC h₃
  have hsum := (IsRIntersectionNumber.eq_and_linear k sX C).2 D N r₂ L₂ r₃ L₃ x₂ x₃ 1 c h₂ h₃
  rw [one_smul] at hsum
  rw [(IsRIntersectionNumber.eq_and_linear k sX C).1 _ r₁ L₁ _ _ x₁ _ h₁ hsum, h0]
  ring

/-- The sum of numerically trivial divisors is numerically trivial. -/
private theorem isNumericallyTrivialOver_add_smul_aux {T N : RDivisor X}
    (hT : IsNumericallyTrivialOver k sX f T) (hN : IsNumericallyTrivialOver k sX f N) (c : ℝ) :
    IsNumericallyTrivialOver k sX f (T + c • N) := by
  refine ⟨isCartierCombination_add_smul_aux hT.1 hN.1 c, ⟨0, Fin.elim0, Fin.elim0, fun j => j.elim0,
    by simp⟩, fun C hC m₁ r₁ L₁ x₁ m₂ r₂ L₂ x₂ h₁ h₂ => ?_⟩
  obtain ⟨_, rT, LT, xT, hxT⟩ := exists_isRIntersectionNumber_aux hT.1 C
  obtain ⟨_, rN, LN, xN, hxN⟩ := exists_isRIntersectionNumber_aux hN.1 C
  have hsum := (IsRIntersectionNumber.eq_and_linear k sX C).2 T N rT LT rN LN xT xN 1 c hxT hxN
  rw [one_smul] at hsum
  rw [(IsRIntersectionNumber.eq_and_linear k sX C).1 _ r₁ L₁ _ _ x₁ _ h₁ hsum,
    (IsRIntersectionNumber.eq_and_linear k sX C).1 _ r₂ L₂ _ _ x₂ _ h₂
      (isRIntersectionNumber_zero_aux C), eq_zero_of_isNumericallyTrivialOver_aux hT hC hxT,
    eq_zero_of_isNumericallyTrivialOver_aux hN hC hxN]
  ring

variable [CompactSpace X]

/-- A principal divisor is numerically trivial over any base. -/
private theorem isNumericallyTrivialOver_principalDivisor_aux (ψ : (RationalFunctions X)ˣ) :
    IsNumericallyTrivialOver k sX f (Divisor.toRDivisor (principalDivisor ψ)) := by
  have hD := Divisor.isCartier_principalDivisor ψ
  have hDc : IsCartierCombination (Divisor.toRDivisor (principalDivisor ψ)) :=
    ⟨1, fun _ => 1, fun _ => principalDivisor ψ, fun _ => hD,
      by simp [MMP.Flips.toRDivisor_eq_mapCoeffs]⟩
  refine ⟨hDc, ⟨0, Fin.elim0, Fin.elim0, fun j => j.elim0, by simp⟩,
    fun C hC m₁ r₁ L₁ x₁ m₂ r₂ L₂ x₂ h₁ h₂ => ?_⟩
  have h₃ := isRIntersectionNumber_sum_aux C (D := Divisor.toRDivisor (principalDivisor ψ))
    (fun _ : Fin 1 => (1 : ℝ)) (fun _ => principalDivisor ψ) (fun _ => hD) (by simp)
  have hdeg : (principalDivisor ψ).degreeOn k sX C.ι C.dim_le hD = 0 :=
    MMP.Flips.Divisor.degreeOn_eq_zero_of_linearlyEquivalent sX C.ι C.dim_le hD
      (Divisor.linearlyEquivalent_principalDivisor_zero ψ)
  rw [(IsRIntersectionNumber.eq_and_linear k sX C).1 _ r₁ L₁ _ _ x₁ _ h₁ h₃,
    (IsRIntersectionNumber.eq_and_linear k sX C).1 _ r₂ L₂ _ _ x₂ _ h₂
      (isRIntersectionNumber_zero_aux C)]
  simp [hdeg]

/-- `G + ∑ cᵢ div ψᵢ` is numerically trivial over `f` when `G` is. -/
private theorem isNumericallyTrivialOver_add_sum_principalDivisor_aux {G : RDivisor X}
    (hG : IsNumericallyTrivialOver k sX f G) {ι : Type*} (s : Finset ι) (c : ι → ℝ)
    (ψ : ι → (RationalFunctions X)ˣ) :
    IsNumericallyTrivialOver k sX f
      (G + ∑ i ∈ s, c i • Divisor.toRDivisor (principalDivisor (ψ i))) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using hG
  | insert a s ha ih =>
    rw [Finset.sum_insert ha]
    have := isNumericallyTrivialOver_add_smul_aux ih
      (isNumericallyTrivialOver_principalDivisor_aux (f := f) (sX := sX) (ψ a)) (c a)
    convert this using 1
    abel

/-- An `ℝ`-Cartier pull-back along `f` has intersection number zero with every proper curve
contracted by `f`, for a suitable presentation. -/
private theorem isRIntersectionNumber_zero_of_isRCartierPullback_aux [IsIntegral X]
    {sZ : Z ⟶ Spec (.of k)} [IsLocallyNoetherian Z] [IsNormal Z] (hZ : IsNormalVariety k sZ)
    (hf : f ≫ sZ = sX) {D : RDivisor Z} {G : RDivisor X} (hD : IsRCartierPullback f D G)
    (γ : ProperCurve sX) (hγ : γ.IsContractedBy f) :
    ∃ (m : ℕ) (r : Fin m → ℝ) (L : Fin m → Divisor X),
      IsRIntersectionNumber k sX G r L γ 0 := by
  haveI : IsSeparated sZ := hZ.1.toIsSeparated
  haveI : LocallyOfFiniteType sZ := hZ.1.toLocallyOfFiniteType
  haveI : QuasiCompact sZ := hZ.1.toQuasiCompact
  haveI : CompactSpace Z := QuasiCompact.compactSpace_of_compactSpace sZ
  obtain ⟨m, r, L, L', hLc, -, hpb, hG⟩ := hD
  choose hB hpb using hpb
  have hL'c : ∀ j, (L' j).IsCartier := fun j => by
    rw [← (hpb j).pullback_eq (hLc j)]; exact (hLc j).isCartier_pullback f (hB j)
  refine ⟨m, r, L', ?_⟩
  have h := isRIntersectionNumber_sum_aux γ r L' hL'c hG
  convert h using 1
  symm
  refine Finset.sum_eq_zero fun j _ => ?_
  have h0 := Divisor.degreeOn_pullback_eq_zero_of_isContractedBy f hf (hLc j) (hB j) γ hγ
  have he : (L j).pullback (hLc j) (hB j) = L' j := (hpb j).pullback_eq (hLc j)
  have key : ∀ (E : Divisor X) (hE : E.IsCartier), E = L' j →
      E.degreeOn k sX γ.ι γ.dim_le hE = 0 →
        (L' j).degreeOn k sX γ.ι γ.dim_le (hL'c j) = 0 := by
    rintro E hE rfl h; exact h
  rw [key _ _ he h0]; simp

/-- A pull-back of an `ℝ`-Cartier divisor along `f` is numerically trivial over `f`. -/
private theorem isNumericallyTrivialOver_of_isRCartierPullback_aux [IsIntegral X]
    {sZ : Z ⟶ Spec (.of k)} [IsLocallyNoetherian Z] [IsNormal Z] (hZ : IsNormalVariety k sZ)
    (hf : f ≫ sZ = sX) {D : RDivisor Z} {G : RDivisor X} (hD : IsRCartierPullback f D G) :
    IsNumericallyTrivialOver k sX f G := by
  have hGc : IsCartierCombination G := by
    obtain ⟨m, r, L, L', hLc, -, hpb, hG⟩ := hD
    refine ⟨m, r, L', fun j => (hpb j).2.isCartier (hLc j), ?_⟩
    rw [hG]; simp only [MMP.Flips.toRDivisor_eq_mapCoeffs]
  refine ⟨hGc, ⟨0, Fin.elim0, Fin.elim0, fun j => j.elim0, by simp⟩, ?_⟩
  intro γ hγ m₁ r₁ L₁ x₁ m₂ r₂ L₂ x₂ h₁ h₂
  obtain ⟨heq, -⟩ := MMP.Flips.IsRIntersectionNumber.eq_and_linear k sX γ
  obtain ⟨m, r, L, h0⟩ := isRIntersectionNumber_zero_of_isRCartierPullback_aux hZ hf hD γ hγ
  rw [heq _ _ _ _ _ _ _ h₁ h0, heq _ _ _ _ _ _ _ h₂ (isRIntersectionNumber_zero_aux γ)]

/-- Positive multiples of relatively ample divisors are relatively ample. -/
private theorem isRelativelyAmple_smul_aux {Y : Scheme.{0}} [IsLocallyNoetherian Y]
    [IsNormal Y] [CompactSpace Y] {g : Y ⟶ Z} {A : RDivisor Y} (hA : IsRelativelyAmple g A)
    {a : ℝ} (ha : 0 < a) : IsRelativelyAmple g (a • A) := by
  obtain ⟨m, r, L, hm, hr, hL, rfl⟩ := hA
  refine ⟨m, fun j => a * r j, L, hm, fun j => mul_pos ha (hr j), hL, ?_⟩
  rw [Finset.smul_sum]
  simp only [smul_smul]

/-- A positive multiple of a relatively ample divisor plus a numerically trivial divisor is
relatively ample. -/
private theorem isRelativelyAmple_smul_add_of_isNumericallyTrivialOver_aux
    [IsAlgClosed k] [CharZero k]
    {sZ : Z ⟶ Spec (.of k)} (hX : IsNormalVariety k sX) (hZ : IsNormalVariety k sZ)
    [IsProper f] (hf : f ≫ sZ = sX) [IsLocallyNoetherian Z] [IsNormal Z]
    (hproj : IsProjective f) {A W : RDivisor X} (hA : IsRelativelyAmple f A)
    (hW : IsNumericallyTrivialOver k sX f W) {a : ℝ} (ha : 0 < a) :
    IsRelativelyAmple f (a • A + W) := by
  have hamp := isRelativelyAmple_smul_aux hA ha
  have hAc : IsCartierCombination (a • A) := by
    obtain ⟨m, r, L, hm, hr, hL, hAeq⟩ := hamp
    exact ⟨m, r, L, fun j => (hL j).1, by rw [hAeq]; simp [MMP.Flips.toRDivisor_eq_mapCoeffs]⟩
  have hne := isNumericallyEquivalentOver_add_smul_aux (f := f) (sX := sX) hAc hW 1
  rw [one_smul] at hne
  exact (relativelyAmple_basics sX _ hX hZ f hf).2.2.2.2.2 hproj _ _ hne hamp

/-- A relatively ample `ℝ`-divisor is `ℝ`-Cartier. -/
private theorem isCartierCombination_of_isRelativelyAmple_aux
    {A : RDivisor X} (hA : IsRelativelyAmple f A) : IsCartierCombination A := by
  obtain ⟨m, r, L, -, -, hL, rfl⟩ := hA
  exact ⟨m, r, L, fun j => (hL j).1, by simp [MMP.Flips.toRDivisor_eq_mapCoeffs]⟩

end Numerics

/-- **A flip for one adjoint divisor is a flip for every anti-ample adjoint divisor.** Let
`f : X ⟶ Z` be a projective morphism of projective varieties with `X` `ℚ`-factorial and
`ρ(X/Z) = 1`, let `(X, Δ)` be log canonical with `-(K + Δ)` `f`-ample and `(X, Δ₀)` Kawamata log
terminal, for a canonical divisor `K` of dimension `n`. If `(f⁺, g)`, with `f⁺` projective, is a
`(K + Δ')`-flip of `f`, then `(f⁺, g)` is a flip of the flipping contraction `f` of `(X, Δ)`. -/
@[mmp "lem_bsl_flip_transfer"]
public theorem IsFlip.isFlipOfPair
    {k : Type} [Field k] {X Z X' : Scheme.{0}} {sX : X ⟶ Spec (.of k)} {sZ : Z ⟶ Spec (.of k)}
    {sX' : X' ⟶ Spec (.of k)}
    [IsIntegral X] [IsLocallyNoetherian X] [IsNormal X] [CompactSpace X] [LocallyOfFiniteType sX]
    [IsLocallyNoetherian X'] [IsNormal X'] [CompactSpace X']
    {f : X ⟶ Z} {fp : X' ⟶ Z} {g : X.RationalMap X'} {n : ℕ} {K : Divisor X}
    {Δ Δ₀ Δ' : RDivisor X}
    (hflip : IsFlip k sX sZ sX' (Divisor.toRDivisor K + Δ') f fp g)
    (hπ : IsProjectiveSetting k sX sZ f) (hQ : MMP.Fourfold.IsQFactorial sX)
    (hfproj : MMP.IsGrothendieckProjective f) (hρ : relativePicardNumber sX f = 1)
    (hΔ : IsLogCanonical sX n K Δ) (hΔ₀ : IsKawamataLogTerminal sX n K Δ₀)
    (hanti : IsRelativelyAntiAmple f (Divisor.toRDivisor K + Δ))
    (hfpproj : MMP.IsGrothendieckProjective fp) :
    MMP.BCHM.IsFlipOfPair sX sZ sX' n K Δ f fp g := by
  classical
  have hZn : IsNormalVariety k sZ := hflip.isNormalVariety_target
  have hX'n : IsNormalVariety k sX' := hflip.isNormalVariety_flip
  have hf : IsSmall k sZ sX f := hflip.isSmall_source
  have hfp : IsSmall k sZ sX' fp := hflip.isSmall
  have hmod : IsModificationOf f fp g := hflip.isModificationOf
  haveI := hπ.isAlgClosed
  haveI := hπ.charZero
  haveI : IsIntegral X' := hX'n.1.toIsIntegral
  haveI : IsIntegral Z := hZn.1.toIsIntegral
  haveI : LocallyOfFiniteType sZ := hZn.1.toLocallyOfFiniteType
  haveI : IsLocallyNoetherian Z := LocallyOfFiniteType.isLocallyNoetherian sZ
  haveI : IsNormal Z := hZn.2
  haveI : QuasiCompact sX := quasiCompact_of_compactSpace sX
  haveI : QuasiCompact sZ := hZn.1.toQuasiCompact
  haveI : QuasiCompact sX' := hX'n.1.toQuasiCompact
  haveI : CompactSpace Z := QuasiCompact.compactSpace_of_compactSpace sZ
  haveI : IsProper fp := hflip.isProper
  have hbf : IsBirationalMorphism f := hf.surjective_and_isBirational.2
  have hbfp : IsBirationalMorphism fp := hfp.surjective_and_isBirational.2
  haveI : IsDominant f := hbf.isDominant
  haveI : IsDominant fp := hbfp.isDominant
  have hKΔc : IsCartierCombination (Divisor.toRDivisor K + Δ) :=
    hQ.isCartierCombination _
  have hPanti : IsRelativelyAntiAmple f (Divisor.toRDivisor K + Δ') := hflip.isRelativelyAntiAmple
  obtain ⟨c, hc, hcN⟩ := exists_neg_isNumericallyTrivialOver_add_smul_aux hρ hPanti hanti
  obtain ⟨D, G, m, cs, ψ, hG, hNeq⟩ :=
    IsNumericallyTrivialOver.exists_isRCartierPullback_add_sum_smul_principalDivisor hπ hZn
      hf.toIsContraction hρ hΔ hΔ₀ hanti hcN
  have hχ : ∀ i, ∃ (χ : (RationalFunctions Z)ˣ) (h : ∀ W : irreducibleComponents X,
      f (componentGenericPoint X W) ∉ (principalDivisor χ).supp),
      pullbackRationalFunction f χ h = ψ i := fun i =>
    MMP.Fourfold.exists_pullbackRationalFunction_eq hbf (ψ i)
  choose χ hχf hχψ using hχ
  have hχp : ∀ i, ∀ W : irreducibleComponents X',
      fp (componentGenericPoint X' W) ∉ (principalDivisor (χ i)).supp := fun i =>
    MMP.Threefold.Resolution.map_componentGenericPoint_notMem_supp_of_isDominant' fp
      (principalDivisor (χ i))
  obtain ⟨m', r', L, L₁, hLc, hD, hpb, hGeq⟩ := hG
  choose hB₁ hpb₁ using hpb
  choose L₂ hL₂ using fun j => MMP.Threefold.Bridges.exists_isPullback_of_isDominant fp (hLc j)
  have hG' : IsRCartierPullback fp D (∑ j, r' j • Divisor.toRDivisor (L₂ j)) :=
    ⟨m', r', L, L₂, hLc, hD, fun j => ⟨_, hL₂ j⟩, rfl⟩
  have hG : IsRCartierPullback f D G :=
    ⟨m', r', L, L₁, hLc, hD, fun j => ⟨hB₁ j, hpb₁ j⟩, hGeq⟩
  have hT := IsModificationOf.transformDivisor_add_sum_smul_principalDivisor hf hfp hmod
    hG hG' Finset.univ cs χ ψ (fun i => pullbackRationalFunction fp (χ i) (hχp i))
    (fun i => ⟨hχf i, hχψ i⟩) (fun i => ⟨hχp i, rfl⟩)
  rw [← hNeq] at hT
  have hsm : RationalMap.transformDivisor g (c • (Divisor.toRDivisor K + Δ')) =
      c • RationalMap.transformDivisor g (Divisor.toRDivisor K + Δ') :=
    (RationalMap.transformDivisorₗ ℝ g).map_smul c _
  rw [map_add, hsm] at hT
  have hP'amp : IsRelativelyAmple fp
      (RationalMap.transformDivisor g (Divisor.toRDivisor K + Δ')) :=
    hflip.isRelativelyAmple_transform
  have hP'c := isCartierCombination_of_isRelativelyAmple_aux hP'amp
  have hWnum : IsNumericallyTrivialOver k sX' fp
      ((∑ j, r' j • Divisor.toRDivisor (L₂ j)) +
        ∑ i ∈ Finset.univ, cs i • Divisor.toRDivisor
          (principalDivisor (pullbackRationalFunction fp (χ i) (hχp i)))) :=
    isNumericallyTrivialOver_add_sum_principalDivisor_aux
      (isNumericallyTrivialOver_of_isRCartierPullback_aux hZn hfp.comp_eq hG') _ _ _
  have hTeq : RationalMap.transformDivisor g (Divisor.toRDivisor K + Δ) =
      (-c) • RationalMap.transformDivisor g (Divisor.toRDivisor K + Δ') +
        ((∑ j, r' j • Divisor.toRDivisor (L₂ j)) +
          ∑ i ∈ Finset.univ, cs i • Divisor.toRDivisor
            (principalDivisor (pullbackRationalFunction fp (χ i) (hχp i)))) := by
    have h := eq_sub_of_add_eq hT
    rw [h, neg_smul]
    abel
  have hflipE : IsFlip k sX sZ sX' (Divisor.toRDivisor K + Δ) f fp g :=
    { isNormalVariety_source := hflip.isNormalVariety_source
      isNormalVariety_target := hZn
      isNormalVariety_flip := hX'n
      isContraction := hflip.isContraction
      isCartierCombination := hKΔc
      isRelativelyAntiAmple := hanti
      isProper := hflip.isProper
      isModificationOf := hmod
      isMorphismInCodimOne := hflip.isMorphismInCodimOne
      isSmall := hfp
      isCartierCombination_transform := by
        rw [hTeq, add_comm]
        exact isCartierCombination_add_smul_aux hWnum.1 hP'c (-c)
      isRelativelyAmple_transform := by
        rw [hTeq]
        exact isRelativelyAmple_smul_add_of_isNumericallyTrivialOver_aux hX'n hZn hfp.comp_eq
          hfpproj hP'amp hWnum (neg_pos.mpr hc)
      isSmall_source := hf }
  exact ⟨⟨hΔ, hQ, hZn, hfproj, hf, hρ, hanti⟩, hfpproj, hflipE⟩

end MMP.Flips
