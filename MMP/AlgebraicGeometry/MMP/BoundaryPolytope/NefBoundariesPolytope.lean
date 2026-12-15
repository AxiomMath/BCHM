module
public import Mathlib
public import MMP.Attr
public import MMP.AlgebraicGeometry.MMP.BoundaryPolytope.NefBoundaries
public import MMP.AlgebraicGeometry.MMP.BoundaryPolytope.RationalAffineSubspace
public import MMP.AlgebraicGeometry.MMP.BoundaryPolytope.RationalPolytope
public import MMP.AlgebraicGeometry.Singularities.PairClasses
public import MMP.AlgebraicGeometry.MMP.BoundaryPolytope.RCartierLocusRational
public import MMP.AlgebraicGeometry.MMP.BoundaryPolytope.PolytopeCoordinates
public import MMP.AlgebraicGeometry.MMP.BoundaryPolytope.IntersectionNumberAffine
public import MMP.AlgebraicGeometry.MMP.BoundaryPolytope.NefTestFiniteRays

/-!
# Boundaries with nef log canonical divisor in Shokurov's polytope form a rational polytope

Let `π : X ⟶ U` be a morphism of normal projective complex varieties, `V` a rational affine
subspace of the `ℝ`-divisors on `X` and `A` an effective `π`-ample `ℚ`-Cartier `ℚ`-divisor, and
suppose that `(X, Δ₀)` is Kawamata log terminal for some `ℝ`-divisor `Δ₀`. Shokurov's polytope
`𝓛_A(V)` is the set of divisors `Δ ∈ A + V` such that `(X, Δ)` is log canonical. Write `K_X` for
a canonical divisor of `X`. The nef part `𝓝_{A,π}(V) = {Δ ∈ 𝓛_A(V) : K_X + Δ is nef over U}` of
`𝓛_A(V)` is a rational polytope.

## Main results

* `isRationalPolytope_nefBoundaries`: `𝓝_{A,π}(V)` is a rational polytope.

## Implementation notes

The varieties are over `ℂ`, in `Scheme.{0}`, and `π` is a morphism over `ℂ`. The set
`𝓝_{A,π}(V)` is `nefBoundaries` and `𝓛_A(V)` is `logCanonicalBoundaries`, which take a divisor `K`
of `X` and a dimension `n` as arguments. The klt hypothesis on `(X, Δ₀)` is stated with respect to
`K` and `n`, which forces `K` to be a canonical divisor of `X` and `n` to be the dimension of `X`.
The `π`-ampleness of the `ℚ`-divisor `A` is `Flips.IsRelativelyAmple` of its image
`Mori.QDivisor.toRDivisor A`.

## References

* [C. Birkar, P. Cascini, C. Hacon, J. McKernan, *Existence of minimal models for varieties of
  log general type*][BCHM], Theorem 3.11.1
-/

open CategoryTheory AlgebraicGeometry

namespace MMP.BCHM

open MMP.Mori MMP.Flips

/-- **The nef part of Shokurov's polytope is a rational polytope** ([BCHM], Theorem 3.11.1). Let
`π : X ⟶ U` be a morphism over `ℂ` of normal projective complex varieties, `K` a divisor of `X`,
`V` a rational affine subspace of the `ℝ`-divisors on `X` and `A` an effective `π`-ample
`ℚ`-Cartier `ℚ`-divisor. Suppose that `(X, Δ₀)` is Kawamata log terminal with respect to `K` and
the dimension `n`, and let `𝓛_A(V)` be the set of `Δ ∈ A + V` such that `(X, Δ)` is log
canonical. Then `𝓝_{A,π}(V) = {Δ ∈ 𝓛_A(V) : K + Δ is nef over U}` is a rational polytope. -/
@[mmp "thm_bcv_polytopal"]
public theorem isRationalPolytope_nefBoundaries
    {X U : Scheme.{0}} {sX : X ⟶ Spec (.of ℂ)} {sU : U ⟶ Spec (.of ℂ)}
    [IsIntegral X] [IsLocallyNoetherian X] [IsNormal X] [CompactSpace X]
    [LocallyOfFiniteType sX] (hX : Mori.IsProjectiveVariety ℂ sX)
    (hU : Mori.IsProjectiveVariety ℂ sU) [IsNormal U] {π : X ⟶ U} (hπ : π ≫ sU = sX)
    {n : ℕ} {K : Divisor X} {V : Set (RDivisor X)} (hV : RDivisor.IsRationalAffineSubspace V)
    {A : QDivisor X} (hA : A.IsEffective) (hAQ : A.IsQCartier)
    (hAamp : IsRelativelyAmple π (QDivisor.toRDivisor A))
    {Δ₀ : RDivisor X} (hΔ₀ : IsKawamataLogTerminal sX n K Δ₀) :
    RDivisor.IsRationalPolytope (nefBoundaries sX n K π (QDivisor.toRDivisor A) V) := by
  classical
  haveI hXv : AlgebraicGeometry.IsVariety ℂ sX := hX.toIsVariety
  haveI : QuasiCompact sX := quasiCompact_of_compactSpace sX
  have hXq : Mori.IsQuasiProjectiveVariety ℂ sX :=
    AlgebraicGeometry.IsProjectiveVariety.isQuasiProjectiveVariety ℂ sX
  have hXn : Mori.IsNormalVariety ℂ sX := ⟨hXv, inferInstance⟩
  have hK : K.IsCanonicalDivisor sX n := hΔ₀.2.1
  obtain ⟨p, D₀, D, hVeq⟩ := id hV
  obtain ⟨r, E, hEinj, hAs, hD0s, hDs, hsupp, hpoly⟩ :=
    exists_coeff_isRationalPolytope_logCanonicalBoundaries (sX := sX) hXq D₀ D hVeq n K A
  obtain ⟨N, S, -, -, hS⟩ :=
    exists_isRationalCurve_forall_mem_logCanonicalBoundaries_isRelativelyNef_iff hX hU π hπ hV
      hAamp hA hΔ₀
  set L := logCanonicalBoundaries sX n K (QDivisor.toRDivisor A) V with hL
  have hcart : ∀ Δ ∈ L, IsCartierCombination (Divisor.toRDivisor K + Δ) :=
    fun Δ hΔ => hΔ.2.2.2.2.1
  let VA : Set (RDivisor X) := Set.range fun t : Fin p → ℝ =>
      QDivisor.toRDivisor (A + D₀) + ∑ i, t i • QDivisor.toRDivisor (D i)
  have hVA : RDivisor.IsRationalAffineSubspace VA := ⟨p, A + D₀, D, rfl⟩
  have hLVA : ∀ Δ ∈ L, Δ ∈ VA := by
    intro Δ hΔ
    obtain ⟨B, ⟨hBV, -⟩, rfl⟩ := Set.mem_vadd_set.1 hΔ.1
    rw [hVeq] at hBV
    obtain ⟨t, rfl⟩ := hBV
    exact ⟨t, by simp only [vadd_eq_add, map_add, add_assoc]⟩
  rcases RDivisor.IsRationalAffineSubspace.eq_empty_or_isRationalAffineSubspace_sep hXn hK hVA
    with hW | hW
  · have hLe : L = ∅ := by
      refine Set.eq_empty_of_forall_notMem fun Δ hΔ => ?_
      have : Δ ∈ {B ∈ VA | IsCartierCombination (Divisor.toRDivisor K + B)} :=
        ⟨hLVA Δ hΔ, hcart Δ hΔ⟩
      rw [hW] at this
      exact this
    have hNe : nefBoundaries sX n K π (QDivisor.toRDivisor A) V = ∅ :=
      Set.eq_empty_of_subset_empty (hLe ▸ fun Δ hΔ => hΔ.1)
    rw [hNe]
    refine ⟨r, E, hEinj, by simp, ?_⟩
    rw [Set.image_empty]
    rw [hLe, Set.image_empty] at hpoly
    exact hpoly
  · have hWsupp : ∀ Γ ∈ {B ∈ VA | IsCartierCombination (Divisor.toRDivisor K + B)},
        ∀ P, Γ.coeff P ≠ 0 → P ∈ Finset.univ.image E := by
      rintro Γ ⟨⟨t, rfl⟩, -⟩ P hP
      simp only [Finset.mem_image, Finset.mem_univ, true_and]
      by_contra hPE
      apply hP
      have hA0 : A.coeff P = 0 := by
        by_contra h
        obtain ⟨i, hi⟩ := hAs P h
        exact hPE ⟨i, hi⟩
      have hD00 : D₀.coeff P = 0 := by
        by_contra h
        obtain ⟨i, hi⟩ := hD0s P h
        exact hPE ⟨i, hi⟩
      have hDi0 : ∀ i, (D i).coeff P = 0 := by
        intro i
        by_contra h
        obtain ⟨j, hj⟩ := hDs i P h
        exact hPE ⟨j, hj⟩
      have hA0' : A P = 0 := hA0
      have hD00' : D₀ P = 0 := hD00
      have hDi0' : ∀ i, D i P = 0 := hDi0
      show ((QDivisor.toRDivisor (A + D₀) + ∑ i, t i • QDivisor.toRDivisor (D i) :
        RDivisor X)) P = 0
      have e : ∀ Q : QDivisor X, (QDivisor.toRDivisor Q) P = ((Q P : ℚ) : ℝ) := fun _ => rfl
      simp [Finsupp.finset_sum_apply, e, hA0', hD00', hDi0']
    have hlam : ∀ i : Fin N, ∃ (c₀ : ℚ) (cc : Mori.PrimeDivisor X → ℚ),
        ∀ Γ ∈ {B ∈ VA | IsCartierCombination (Divisor.toRDivisor K + B)},
          ∀ (m : ℕ) (r : Fin m → ℝ) (L : Fin m → Divisor X) (x : ℝ),
          IsRIntersectionNumber ℂ sX (Divisor.toRDivisor K + Γ) r L (S i) x →
            x = c₀ + ∑ P ∈ Finset.univ.image E, (cc P : ℝ) * Γ.coeff P :=
      fun i => RDivisor.IsRationalAffineSubspace.exists_rat_eq_add_sum_coeff_of_isRIntersectionNumber
        sX K _ hW hWsupp (fun Γ hΓ => hΓ.2) (S i)
    choose c₀ cc hcc using hlam
    let lam : Fin N → (Fin r → ℚ) × ℚ := fun i => (fun j => cc i (E j), c₀ i)
    have key : ∀ Δ ∈ L, ∀ i, MMP.Fourfold.ratAffineForm (lam i) (fun j => Δ.coeff (E j)) =
        c₀ i + ∑ P ∈ Finset.univ.image E, (cc i P : ℝ) * Δ.coeff P := by
      intro Δ hΔ i
      unfold MMP.Fourfold.ratAffineForm
      rw [Finset.sum_image (fun a _ b _ h => hEinj h), add_comm]
    obtain ⟨⟨E0, I0, hP⟩, hbdd⟩ := hpoly
    refine ⟨r, E, hEinj, fun Δ hΔ => hsupp Δ hΔ.1,
      ⟨⟨E0, I0 ∪ Finset.univ.image lam, ?_⟩, hbdd.subset (Set.image_mono fun Δ hΔ => hΔ.1)⟩⟩
    ext y
    constructor
    · rintro ⟨Δ, ⟨hΔ, hnef⟩, rfl⟩
      have hy := (Set.ext_iff.1 hP (fun j => Δ.coeff (E j))).1 ⟨Δ, hΔ, rfl⟩
      obtain ⟨hE, hI⟩ := hy
      refine ⟨hE, fun f hf => ?_⟩
      rcases Finset.mem_union.1 hf with hf | hf
      · exact hI f hf
      · obtain ⟨i, -, rfl⟩ := Finset.mem_image.1 hf
        obtain ⟨m, r', L', hL', hDeq⟩ := hcart Δ hΔ
        choose d hd using fun j => exists_isCartierIntersectionNumber (k := ℂ) (S i) (L' j) (hL' j)
        have hx : IsRIntersectionNumber ℂ sX (Divisor.toRDivisor K + Δ) r' L' (S i)
            (∑ j, r' j * d j) := ⟨hL', d, hDeq, hd, rfl⟩
        rw [key Δ hΔ i, ← hcc i Δ ⟨hLVA Δ hΔ, hcart Δ hΔ⟩ m r' L' _ hx]
        exact ((hS Δ hΔ).1 hnef) i m r' L' _ hx
    · rintro ⟨hE, hI⟩
      have hy := (Set.ext_iff.1 hP y).2
        ⟨hE, fun f hf => hI f (Finset.mem_union_left _ hf)⟩
      obtain ⟨Δ, hΔ, rfl⟩ := hy
      refine ⟨Δ, ⟨hΔ, (hS Δ hΔ).2 ?_⟩, rfl⟩
      intro i m r' L' x hx
      rw [hcc i Δ ⟨hLVA Δ hΔ, hcart Δ hΔ⟩ m r' L' x hx, ← key Δ hΔ i]
      exact hI _ (Finset.mem_union_right _ (Finset.mem_image_of_mem _ (Finset.mem_univ i)))

end MMP.BCHM
