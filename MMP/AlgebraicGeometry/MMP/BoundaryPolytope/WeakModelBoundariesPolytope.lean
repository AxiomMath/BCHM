module
public import Mathlib
public import MMP.Attr
public import MMP.AlgebraicGeometry.MMP.BoundaryPolytope.WeakModelBoundaries
public import MMP.AlgebraicGeometry.MMP.BoundaryPolytope.RationalAffineSubspace
public import MMP.AlgebraicGeometry.MMP.BoundaryPolytope.RationalPolytope
public import MMP.AlgebraicGeometry.MMP.Contraction.BirationalContractionOver
public import MMP.AlgebraicGeometry.MMP.BoundaryPolytope.PolytopeCoordinates
public import MMP.AlgebraicGeometry.MMP.BoundaryPolytope.RCartierLocusRational
public import MMP.Analysis.Convex.Polyhedron.RationalCoordinates
public import MMP.AlgebraicGeometry.MMP.BoundaryPolytope.PullbackCoefficientAffine
public import MMP.AlgebraicGeometry.MMP.BoundaryPolytope.IntersectionNumberAffine
public import MMP.Analysis.Convex.Polyhedron.CompactLocalInequalities
public import MMP.AlgebraicGeometry.MMP.BoundaryPolytope.NefTestConeDecomposition
public import MMP.AlgebraicGeometry.MMP.BoundaryPolytope.WeakModelLocalConeDecomposition
public import MMP.AlgebraicGeometry.MMP.BoundaryPolytope.WeakModelPseudoEffective
public import MMP.AlgebraicGeometry.Positivity.PseudoEffectiveDominant
public import MMP.AlgebraicGeometry.MMP.MinimalModel.NonPositiveOfEffectivePushforward
public import MMP.AlgebraicGeometry.MMP.MinimalModel.NonPositiveCommonResolution
public import MMP.AlgebraicGeometry.Divisor.Birational.StrictTransform
public import MMP.AlgebraicGeometry.Singularities.LogResolution.AntiAmpleCommonResolution
public import MMP.AlgebraicGeometry.Variety.ProjectiveOverProjective
public import MMP.AlgebraicGeometry.Divisor.Birational.PushforwardCoefficient
public import MMP.AlgebraicGeometry.Divisor.Birational.PushforwardCommonResolution
public import MMP.AlgebraicGeometry.MMP.MinimalModel.NegativeOfLogDiscrepancy
public import MMP.AlgebraicGeometry.Divisor.BirationalPushforward

/-!
# The boundaries with a given weak log canonical model form a rational polytope

Let `π : X ⟶ U` be a morphism of normal projective complex varieties, `V` a rational affine
subspace of the `ℝ`-divisors on `X`, `A` an effective `π`-ample `ℚ`-Cartier `ℚ`-divisor, and `K_X`
a canonical divisor of `X` such that some pair `(X, Δ₀)` is Kawamata log terminal. Let
`φ : X ⤏ Y` be a birational contraction over `U` onto a normal variety `Y` with a projective
morphism `π_Y : Y ⟶ U`. Let `𝓔_{A,π}(V)` be the set of log canonical boundaries `Δ ∈ A + V` for
which `K_X + Δ` is pseudo-effective over `U`, and let `𝓦_{φ,A,π}(V) ⊆ 𝓔_{A,π}(V)` be the subset
of those `Δ` for which `φ` is a weak log canonical model of `K_X + Δ` over `U`. Then
`𝓦_{φ,A,π}(V)` is a rational polytope.

## Main results

* `isRationalPolytope_weakLogCanonicalModelBoundaries`: `𝓦_{φ,A,π}(V)` is a rational polytope.

## Implementation notes

The varieties are over `ℂ`, in `Scheme.{0}`; `X` and `U` are normal projective varieties, `Y` is a
normal variety, and `π`, `π_Y` are morphisms over `ℂ`. The projectivity of `π` and `π_Y` is part of
`RationalMap.IsBirationalContractionOver`. The set `𝓦_{φ,A,π}(V)` is
`weakLogCanonicalModelBoundaries` and `𝓔_{A,π}(V)` is `pseudoEffectiveBoundaries`, both computed
with respect to the dimension `n` of `X` and the canonical divisor `K_X`, written `K`. The
`π`-ampleness of the `ℚ`-divisor `A` is `Flips.IsRelativelyAmple` of its image
`Mori.QDivisor.toRDivisor A`.

## References

* [C. Birkar, P. Cascini, C. Hacon, J. McKernan, *Existence of minimal models for varieties of
  log general type*][BCHM], Corollary 3.11.2
-/

open CategoryTheory AlgebraicGeometry MMP.Fourfold

namespace MMP.BCHM

open MMP.Mori MMP.Flips

section RationalAffine

variable {r : ℕ}

/-- A rational affine function on `ℝ^r`. -/
private def IsRatAff (f : (Fin r → ℝ) → ℝ) : Prop := ∃ d : (Fin r → ℚ) × ℚ, f = ratAffineForm d

private theorem IsRatAff.continuous {f : (Fin r → ℝ) → ℝ} (hf : IsRatAff f) : Continuous f := by
  obtain ⟨d, rfl⟩ := hf
  exact continuous_ratAffineForm d

private theorem isClosed_of_isRationalPolyhedron {N : Set (Fin r → ℝ)}
    (hN : MMP.IsRationalPolyhedron N) : IsClosed N := by
  obtain ⟨E, I, rfl⟩ := hN
  have h1 : IsClosed {x : Fin r → ℝ | ∀ f ∈ E, ratAffineForm f x = 0} := by
    simp only [Set.setOf_forall]
    exact isClosed_biInter fun f _ => isClosed_eq (continuous_ratAffineForm f) continuous_const
  have h2 : IsClosed {x : Fin r → ℝ | ∀ f ∈ I, 0 ≤ ratAffineForm f x} := by
    simp only [Set.setOf_forall]
    exact isClosed_biInter fun f _ => isClosed_le continuous_const (continuous_ratAffineForm f)
  exact h1.inter h2

/-- Adding finitely many rational affine equations and inequalities to a rational polyhedron. -/
private theorem isRationalPolyhedron_inter {N : Set (Fin r → ℝ)} (hN : MMP.IsRationalPolyhedron N)
    {ι κ : Type*} [Finite ι] [Finite κ] (f : ι → (Fin r → ℝ) → ℝ) (hf : ∀ i, IsRatAff (f i))
    (g : κ → (Fin r → ℝ) → ℝ) (hg : ∀ k, IsRatAff (g k)) :
    MMP.IsRationalPolyhedron {x | x ∈ N ∧ (∀ i, f i x = 0) ∧ ∀ k, 0 ≤ g k x} := by
  classical
  obtain ⟨E, I, rfl⟩ := hN
  haveI := Fintype.ofFinite ι
  haveI := Fintype.ofFinite κ
  choose df hdf using hf
  choose dg hdg using hg
  refine ⟨E ∪ Finset.univ.image df, I ∪ Finset.univ.image dg, ?_⟩
  ext x
  simp only [Set.mem_setOf_eq, Finset.mem_union, Finset.mem_image, Finset.mem_univ, true_and]
  constructor
  · rintro ⟨⟨h1, h2⟩, h3, h4⟩
    refine ⟨fun d hd => ?_, fun d hd => ?_⟩
    · rcases hd with hd | ⟨i, rfl⟩
      · exact h1 d hd
      · rw [← hdf i]; exact h3 i
    · rcases hd with hd | ⟨i, rfl⟩
      · exact h2 d hd
      · rw [← hdg i]; exact h4 i
  · rintro ⟨h1, h2⟩
    refine ⟨⟨fun d hd => h1 d (Or.inl hd), fun d hd => h2 d (Or.inl hd)⟩, fun i => ?_, fun k => ?_⟩
    · rw [hdf i]; exact h1 _ (Or.inr ⟨i, rfl⟩)
    · rw [hdg k]; exact h2 _ (Or.inr ⟨k, rfl⟩)

/-- **Gluing local descriptions on a rational polytope.** Let `L` be a rational polytope and
`Q ⊆ L` a subset lying in the polytope `P` cut out of `L` by finitely many rational affine
equations and inequalities. If every `ν j` is non-negative on `Q` and near each point of `P` the
set `Q` is cut out of `P` by finitely many of the inequalities `ν j ≥ 0`, then `Q` is a rational
polytope. -/
private theorem isRationalPolytope_of_local {L Q : Set (Fin r → ℝ)}
    (hL : MMP.IsRationalPolytope L)
    {ι κ : Type*} [Finite ι] [Finite κ] (f : ι → (Fin r → ℝ) → ℝ) (hf : ∀ i, IsRatAff (f i))
    (g : κ → (Fin r → ℝ) → ℝ) (hg : ∀ k, IsRatAff (g k))
    {J : Type*} (ν : J → (Fin r → ℝ) → ℝ) (hν : ∀ j, IsRatAff (ν j))
    (hQ : Q ⊆ {x | x ∈ L ∧ (∀ i, f i x = 0) ∧ ∀ k, 0 ≤ g k x})
    (hQν : ∀ j, ∀ y ∈ Q, 0 ≤ ν j y)
    (hloc : ∀ x ∈ {x | x ∈ L ∧ (∀ i, f i x = 0) ∧ ∀ k, 0 ≤ g k x},
      ∃ O : Set (Fin r → ℝ), IsOpen O ∧ x ∈ O ∧ ∃ s : Finset J,
        ∀ y ∈ {x | x ∈ L ∧ (∀ i, f i x = 0) ∧ ∀ k, 0 ≤ g k x} ∩ O,
          (∀ j ∈ s, 0 ≤ ν j y) → y ∈ Q) :
    MMP.IsRationalPolytope Q := by
  classical
  obtain ⟨hLp, hLb⟩ := hL
  set P : Set (Fin r → ℝ) := {x | x ∈ L ∧ (∀ i, f i x = 0) ∧ ∀ k, 0 ≤ g k x} with hP
  have hPpoly : MMP.IsRationalPolyhedron P := isRationalPolyhedron_inter hLp f hf g hg
  have hPsub : P ⊆ L := fun x hx => hx.1
  have hPcl : IsClosed P := isClosed_of_isRationalPolyhedron hPpoly
  have hPb : Bornology.IsBounded P := hLb.subset hPsub
  have hPc : IsCompact P := Metric.isCompact_of_isClosed_isBounded hPcl hPb
  obtain ⟨t, ht⟩ := exists_finset_eq_setOf_forall_nonneg_of_isCompact hPc hQ ν hQν hloc
  refine ⟨?_, hLb.subset (hQ.trans hPsub)⟩
  obtain ⟨E, I, hEI⟩ := hPpoly
  choose d hd using fun j : J => hν j
  refine ⟨E, I ∪ t.image d, ?_⟩
  rw [ht, hEI]
  ext x
  simp only [Set.mem_setOf_eq, Finset.mem_union, Finset.mem_image]
  constructor
  · rintro ⟨⟨h1, h2⟩, h3⟩
    refine ⟨h1, fun e he => ?_⟩
    rcases he with he | ⟨j, hj, rfl⟩
    · exact h2 e he
    · rw [← hd j]; exact h3 j hj
  · rintro ⟨h1, h2⟩
    refine ⟨⟨h1, fun e he => h2 e (Or.inl he)⟩, fun j hj => ?_⟩
    rw [hd j]; exact h2 _ (Or.inr ⟨j, hj, rfl⟩)

/-- **Rational affine functions vanishing on a set are detected on finitely many points.** -/
private theorem exists_finset_forall_ratAffineForm_eq_zero (S : Set (Fin r → ℝ)) :
    ∃ F : Finset (Fin r → ℝ), (F : Set (Fin r → ℝ)) ⊆ S ∧
      ∀ d : (Fin r → ℚ) × ℚ, (∀ x ∈ F, ratAffineForm d x = 0) → ∀ x ∈ S, ratAffineForm d x = 0 := by
  classical
  obtain ⟨t, hts, htspan, htind⟩ := exists_affineIndependent ℝ (Fin r → ℝ) S
  have htfin : t.Finite := finite_set_of_fin_dim_affineIndependent ℝ htind
  refine ⟨htfin.toFinset, by simpa using hts, fun d hd x hx => ?_⟩
  let Z : AffineSubspace ℝ (Fin r → ℝ) :=
    { carrier := {x | ratAffineForm d x = 0}
      smul_vsub_vadd_mem' := fun c p₁ p₂ p₃ h₁ h₂ h₃ => by
        simp only [vsub_eq_sub, vadd_eq_add, Set.mem_setOf_eq] at h₁ h₂ h₃ ⊢
        rw [ratAffineForm_affine d c p₁ p₂ p₃, h₁, h₂, h₃]
        ring }
  have h1 : affineSpan ℝ t ≤ Z := affineSpan_le.2 fun x hx' => hd x (by simpa using hx')
  have h2 : x ∈ affineSpan ℝ t := htspan ▸ subset_affineSpan ℝ S hx
  exact h1 h2

private theorem ratAffineForm_sub (a b : (Fin r → ℚ) × ℚ) (x : Fin r → ℝ) :
    ratAffineForm (a.1 - b.1, a.2 - b.2) x = ratAffineForm a x - ratAffineForm b x := by
  simp only [ratAffineForm, Pi.sub_apply, Rat.cast_sub, sub_mul, Finset.sum_sub_distrib]
  ring

end RationalAffine

section Coordinates

/-- The equations of a rational affine subspace of divisors supported on a finite set. -/
private theorem exists_eqs_of_isRAS {Y : Scheme.{0}} {C : Set (RDivisor Y)}
    (hC : RDivisor.IsRationalAffineSubspace C) (𝒬 : Finset (Mori.PrimeDivisor Y))
    (hsupp : ∀ Γ ∈ C, ∀ P, Γ.coeff P ≠ 0 → P ∈ 𝒬) :
    ∃ (N : ℕ) (a : Fin N → Mori.PrimeDivisor Y → ℚ) (c : Fin N → ℚ), ∀ Γ : RDivisor Y,
      (∀ P, Γ.coeff P ≠ 0 → P ∈ 𝒬) →
      (Γ ∈ C ↔ ∀ k, ∑ P ∈ 𝒬, (a k P : ℝ) * Γ.coeff P + c k = 0) := by
  classical
  set W : Set (𝒬 → ℝ) := (fun (Γ : RDivisor Y) (P : 𝒬) => Γ.coeff P) '' C with hWdef
  have hWrat : IsRationalAffineSubspace W := by
    obtain ⟨p, D₀, D, hWeq⟩ := hC
    refine ⟨p, fun P => D₀ P, fun i P => D i P, ?_⟩
    rw [hWdef, hWeq, ← Set.range_comp]
    congr 1
    funext t P
    simp [Finsupp.finset_sum_apply, Finset.sum_apply, DivisorWithCoeffs.coeff_apply]
    rfl
  obtain ⟨m, hm, w₀, e, a', c', -, -, -, hWeq⟩ := hWrat.exists_rational_coordinates
  refine ⟨Fintype.card 𝒬,
    fun k P => if m ≤ (k : ℕ) then (if h : P ∈ 𝒬 then a' k ⟨P, h⟩ else 0) else 0,
    fun k => if m ≤ (k : ℕ) then c' k else 0, fun Γ hΓ => ?_⟩
  have key : ∀ k : Fin (Fintype.card 𝒬),
      ∑ P ∈ 𝒬, ((if m ≤ (k : ℕ) then (if h : P ∈ 𝒬 then a' k ⟨P, h⟩ else 0) else 0 : ℚ) : ℝ) *
          Γ.coeff P + ((if m ≤ (k : ℕ) then c' k else 0 : ℚ) : ℝ) =
        if m ≤ (k : ℕ) then ∑ j : 𝒬, (a' k j : ℝ) * Γ.coeff j + c' k else 0 := by
    intro k
    by_cases hk : m ≤ (k : ℕ)
    · simp only [hk, if_true]
      congr 1
      rw [← Finset.sum_coe_sort 𝒬]
      refine Finset.sum_congr rfl fun P _ => ?_
      simp [P.2]
    · simp [hk]
  simp only [key]
  constructor
  · intro hΓC k
    by_cases hk : m ≤ (k : ℕ)
    · simp only [hk, if_true]
      have : (fun P : 𝒬 => Γ.coeff P) ∈ W := ⟨Γ, hΓC, rfl⟩
      rw [hWeq] at this
      exact this k hk
    · simp [hk]
  · intro h
    have hx : (fun P : 𝒬 => Γ.coeff P) ∈ W := by
      rw [hWeq]
      intro k hk
      have := h k
      simpa [hk] using this
    obtain ⟨Γ', hΓ'C, hΓ'⟩ := hx
    have : Γ' = Γ := by
      refine Finsupp.ext fun P => ?_
      by_cases hP : P ∈ 𝒬
      · have := congrFun hΓ' ⟨P, hP⟩
        simpa [DivisorWithCoeffs.coeff_apply] using this
      · have h1 : Γ'.coeff P = 0 := by
          by_contra hne; exact hP (hsupp Γ' hΓ'C P hne)
        have h2 : Γ.coeff P = 0 := by
          by_contra hne; exact hP (hΓ P hne)
        simpa [DivisorWithCoeffs.coeff_apply] using h1.trans h2.symm
    rw [← this]; exact hΓ'C

/-- A finite combination of coefficients of a divisor supported on `E₁, …, E_r` is a rational
affine function of the coefficient vector. -/
private theorem exists_ratAffineForm_sum_coeff {X : Scheme.{0}} {r : ℕ}
    {E : Fin r → Mori.PrimeDivisor X} (hE : Function.Injective E) {ι : Type*} (s : Finset ι)
    (σ : ι → Mori.PrimeDivisor X) (b : ι → ℚ) (c₀ : ℚ) :
    ∃ d : (Fin r → ℚ) × ℚ, ∀ Δ : RDivisor X, (∀ Γ, Δ.coeff Γ ≠ 0 → Γ ∈ Set.range E) →
      ∑ i ∈ s, (b i : ℝ) * Δ.coeff (σ i) + c₀ = ratAffineForm d (fun j => Δ.coeff (E j)) := by
  classical
  refine ⟨(fun j => ∑ i ∈ s, if σ i = E j then b i else 0, c₀), fun Δ hΔ => ?_⟩
  simp only [ratAffineForm]
  congr 1
  have h1 : ∀ i ∈ s, ∑ j, (((if σ i = E j then b i else 0 : ℚ)) : ℝ) * Δ.coeff (E j) =
      (b i : ℝ) * Δ.coeff (σ i) := by
    intro i _
    by_cases h : σ i ∈ Set.range E
    · obtain ⟨j₀, hj₀⟩ := h
      rw [Finset.sum_eq_single j₀]
      · simp [hj₀]
      · intro j _ hj
        have : σ i ≠ E j := fun h' => hj (hE (hj₀.trans h')).symm
        simp [this]
      · simp
    · have h0 : Δ.coeff (σ i) = 0 := by
        by_contra hne; exact h (hΔ _ hne)
      rw [h0, mul_zero]
      refine Finset.sum_eq_zero fun j _ => ?_
      have : σ i ≠ E j := fun h' => h ⟨j, h'.symm⟩
      simp [this]
  calc ∑ i ∈ s, (b i : ℝ) * Δ.coeff (σ i)
      = ∑ i ∈ s, ∑ j, (((if σ i = E j then b i else 0 : ℚ)) : ℝ) * Δ.coeff (E j) :=
        Finset.sum_congr rfl fun i hi => (h1 i hi).symm
    _ = ∑ j, ∑ i ∈ s, (((if σ i = E j then b i else 0 : ℚ)) : ℝ) * Δ.coeff (E j) :=
        Finset.sum_comm
    _ = ∑ j, ((∑ i ∈ s, (if σ i = E j then b i else 0 : ℚ) : ℚ) : ℝ) * Δ.coeff (E j) := by
        refine Finset.sum_congr rfl fun j _ => ?_
        rw [← Finset.sum_mul]; push_cast; rfl

end Coordinates

section NonPos

variable {X Y U W : Scheme.{0}} {sX : X ⟶ Spec (.of ℂ)} {sY : Y ⟶ Spec (.of ℂ)}

/-- On a common resolution, `p_* E ≥ 0` is a condition on the coefficients along the strict
transforms. -/
private theorem transformDivisor_nonneg_iff_forall_coeff
    (hX : IsNormalVariety ℂ sX) {p : W ⟶ X} (hW : Mori.IsVariety ℂ (p ≫ sX)) [IsProper p]
    (hpb : IsBirationalMorphism p) (E : RDivisor W) :
    0 ≤ Mori.RationalMap.transformDivisor (X := W) p.toRationalMap E ↔
      ∀ (G : Mori.PrimeDivisor W) (P : Mori.PrimeDivisor X),
        Mori.RationalMap.transformPrimeDivisor (X := W) p.toRationalMap G = some P →
          0 ≤ E.coeff G := by
  classical
  constructor
  · intro h G P hG
    obtain ⟨G₀, hG₀, huniq⟩ := existsUnique_transformPrimeDivisor_eq_some hX hW hpb P
    have hGG : G = G₀ := huniq G hG
    subst hGG
    have hcoeff : (Mori.RationalMap.transformDivisor (X := W) p.toRationalMap E).coeff P =
        E.coeff G := MMP.Positivity.mapPrimeDivisors_apply_of_forall_eq hG huniq E
    have := Finsupp.le_def.1 h P
    rw [Finsupp.coe_zero, Pi.zero_apply] at this
    rw [← hcoeff]
    exact this
  · intro h
    refine Finsupp.le_def.2 fun P => ?_
    obtain ⟨G, hG, huniq⟩ := existsUnique_transformPrimeDivisor_eq_some hX hW hpb P
    have hcoeff : (Mori.RationalMap.transformDivisor (X := W) p.toRationalMap E).coeff P =
        E.coeff G := MMP.Positivity.mapPrimeDivisors_apply_of_forall_eq hG huniq E
    rw [Finsupp.coe_zero, Pi.zero_apply]
    exact (hcoeff ▸ h G P hG :)

end NonPos

section PushForward

/-- The push-forward of divisors commutes with the change of coefficients `ℤ → ℝ`. -/
private theorem transformDivisor_toRDivisor_aux {X' Y' : Scheme.{0}} (φ : X'.RationalMap Y')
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

/-- The push-forward of divisors commutes with the change of coefficients `ℚ → ℝ`. -/
private theorem transformDivisor_toRDivisor_rat_aux {X' Y' : Scheme.{0}} (φ : X'.RationalMap Y')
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
      ext P
      change (((Finsupp.single Q r : QDivisor Z) P : ℚ) : ℝ) =
        (Finsupp.single Q (r : ℝ) : RDivisor Z) P
      by_cases h : Q = P <;> simp [h, Finsupp.single_apply]
    rw [h1, Mori.RationalMap.transformDivisor_single, Mori.RationalMap.transformDivisor_single]
    rcases Mori.RationalMap.transformPrimeDivisor φ P with _ | Q
    · exact (map_zero QDivisor.toRDivisor).symm
    · exact (h1 Y' Q).symm

/-- `toRDivisor` is injective. -/
private theorem toRDivisor_injective_aux {X' : Scheme.{0}} {D D' : Divisor X'}
    (h : Divisor.toRDivisor D = Divisor.toRDivisor D') : D = D' := by
  refine Finsupp.ext fun P => ?_
  have h2 : ((D.coeff P : ℤ) : ℝ) = ((D'.coeff P : ℤ) : ℝ) := by
    have := congrArg (fun E : RDivisor X' => E.coeff P) h
    simpa only [Divisor.coeff_toRDivisor] using this
  exact Int.cast_injective h2

/-- **The push-forward of a canonical divisor.** For a common resolution `(W, p, q)` of a
birational contraction `φ : X ⤏ Y` of normal varieties, `φ_* K` is a canonical divisor of `Y` for
every canonical divisor `K` of `X`. -/
private theorem isCanonicalDivisor_transformDivisor_aux {X Y W U : Scheme.{0}}
    {sX : X ⟶ Spec (.of ℂ)} {sY : Y ⟶ Spec (.of ℂ)}
    [IsIntegral X] [IsLocallyNoetherian X] [IsNormal X] [CompactSpace X] [LocallyOfFiniteType sX]
    [IsIntegral Y] [IsLocallyNoetherian Y] [IsNormal Y] [CompactSpace Y] [LocallyOfFiniteType sY]
    [IsIntegral W] [IsLocallyNoetherian W] [IsNormal W] [CompactSpace W]
    (hX : IsNormalVariety ℂ sX) (hY : IsNormalVariety ℂ sY) {π : X ⟶ U} {πY : Y ⟶ U}
    {φ : X.RationalMap Y} (hφ : RationalMap.IsBirationalContractionOver π πY φ) {p : W ⟶ X}
    {q : W ⟶ Y}
    (hpq : IsCommonResolution sX sY φ p q) {n : ℕ} {K : Divisor X}
    (hK : K.IsCanonicalDivisor sX n) :
    Divisor.IsCanonicalDivisor sY n (Mori.RationalMap.transformDivisor φ K) := by
  haveI : IsProper p := hpq.isGrothendieckProjective_fst.isProper
  haveI : IsProper q := hpq.isGrothendieckProjective_snd.isProper
  haveI : IsDominant p := hpq.isBirationalMorphism_fst.isDominant
  haveI : IsDominant q := hpq.isBirationalMorphism_snd.isDominant
  have hWp : IsNormalVariety ℂ (p ≫ sX) := hpq.isNormalVariety
  have hss : q ≫ sY = p ≫ sX := hpq.comp_eq_comp
  have hWq : IsNormalVariety ℂ (q ≫ sY) := by rw [hss]; exact hWp
  haveI : LocallyOfFiniteType (p ≫ sX) := hWp.1.toLocallyOfFiniteType
  haveI : LocallyOfFiniteType (q ≫ sY) := hWq.1.toLocallyOfFiniteType
  have hn : topologicalKrullDim X = n := hK.topologicalKrullDim_eq
  have hdW : topologicalKrullDim W = n := by
    haveI := hX.1
    haveI := hWp.1
    exact (MMP.Intersection.topologicalKrullDim_eq_of_isBirationalMorphism sX (p ≫ sX)
      hpq.isBirationalMorphism_fst).symm.trans hn
  have hnY : topologicalKrullDim Y = n := by
    haveI := hY.1
    haveI := hWq.1
    exact (MMP.Intersection.topologicalKrullDim_eq_of_isBirationalMorphism sY (q ≫ sY)
      hpq.isBirationalMorphism_snd).trans hdW
  obtain ⟨K₀, hK₀⟩ := MMP.Mori.exists_isCanonicalDivisor_of_isNormalVariety (p ≫ sX) hWp hdW
  obtain ⟨KY₀, hKY₀⟩ := MMP.Mori.exists_isCanonicalDivisor_of_isNormalVariety sY hY hnY
  obtain ⟨KW, hKW, hpKW⟩ := MMP.Fourfold.TerminalChainComparison.Main.exists_isCanonicalDivisor_transformDivisor_eq
    hX hWp hpq.isBirationalMorphism_fst hK hK₀
  have hKWq : KW.IsCanonicalDivisor (q ≫ sY) n := by rw [hss]; exact hKW
  have hcan := MMP.Fourfold.TerminalChainComparison.Main.isCanonicalDivisor_transformDivisor hY hWq
    hpq.isBirationalMorphism_snd hKY₀ hKWq
  have heq : Mori.RationalMap.transformDivisor φ K =
      Mori.RationalMap.transformDivisor (X := W) q.toRationalMap KW := by
    apply toRDivisor_injective_aux
    have h1 := hpq.transformDivisor_snd_eq hX hY hφ (Divisor.toRDivisor KW)
    rw [transformDivisor_toRDivisor_aux, transformDivisor_toRDivisor_aux, hpKW] at h1
    rw [h1, transformDivisor_toRDivisor_aux]
  rw [heq]
  exact hcan

/-- Every prime divisor of the target of a birational contraction has a coefficient in `φ_* D`
equal to a fixed coefficient in `D`. -/
private theorem exists_sigma {X Y U : Scheme.{0}} {sX : X ⟶ Spec (.of ℂ)}
    {sY : Y ⟶ Spec (.of ℂ)} (hX : Mori.IsVariety ℂ sX) (hY : IsNormalVariety ℂ sY)
    {π : X ⟶ U} {πY : Y ⟶ U} {φ : X.RationalMap Y}
    (hφ : RationalMap.IsBirationalContractionOver π πY φ) :
    ∃ σ : Mori.PrimeDivisor Y → Mori.PrimeDivisor X, ∀ Q,
      Mori.RationalMap.transformPrimeDivisor φ (σ Q) = some Q ∧
      ∀ D : RDivisor X, (Mori.RationalMap.transformDivisor φ D).coeff Q = D.coeff (σ Q) := by
  have : ∀ Q : Mori.PrimeDivisor Y, ∃ P : Mori.PrimeDivisor X,
      Mori.RationalMap.transformPrimeDivisor φ P = some Q := by
    intro Q
    by_contra hne
    exact hφ.not_isInverseExceptional Q fun P hP => hne ⟨P, hP⟩
  choose σ hσ using this
  exact ⟨σ, fun Q => ⟨hσ Q, fun D => hφ.coeff_transformDivisor hX hY (hσ Q) D⟩⟩

end PushForward

section Assemble

variable {X Y U Z : Scheme.{0}} {sX : X ⟶ Spec (.of ℂ)} {sY : Y ⟶ Spec (.of ℂ)}
    {sU : U ⟶ Spec (.of ℂ)}

/-- **Assembly of the polytope from the affine data.** Suppose that the set of `Δ ∈ 𝓛_A(V)` with
`K_Y + φ_* Δ` `ℝ`-Cartier is cut out of `𝓛_A(V)` by rational affine equations `f`, that the
non-positivity of `φ` along a common resolution is expressed by the rational affine inequalities
`g`, and that the intersection numbers with the contracted curves are rational affine functions
`ν`. Then `𝓦_{φ,A,π}(V)` is a rational polytope. -/
private theorem isRationalPolytope_coeff_image_weak
    [IsIntegral X] [IsLocallyNoetherian X] [IsNormal X] [CompactSpace X] [LocallyOfFiniteType sX]
    [IsIntegral Y] [IsLocallyNoetherian Y] [IsNormal Y] [CompactSpace Y]
    [LocallyOfFiniteType sY] [QuasiCompact sY] [IsNormal U] [IsLocallyNoetherian Z] [IsNormal Z]
    (hX : Mori.IsProjectiveVariety ℂ sX) (hY : Mori.IsVariety ℂ sY)
    (hU : Mori.IsProjectiveVariety ℂ sU) {π : X ⟶ U} {πY : Y ⟶ U} [IsDominant π]
    (hπ : π ≫ sU = sX) (hπY : πY ≫ sU = sY) {V : Set (RDivisor X)}
    (hV : RDivisor.IsRationalAffineSubspace V)
    {A : QDivisor X} (hA : A.IsEffective) (hAq : A.IsQCartier)
    (hAπ : IsRelativelyAmple π (QDivisor.toRDivisor A)) {n : ℕ} {K : Divisor X}
    {Δ₀ : RDivisor X} (hΔ₀ : IsKawamataLogTerminal sX n K Δ₀) {φ : X.RationalMap Y}
    (hφ : RationalMap.IsBirationalContractionOver π πY φ)
    {p : Z ⟶ X} {q : Z ⟶ Y} (hpq : IsCommonResolution sX sY φ p q)
    {r : ℕ} {E : Fin r → Mori.PrimeDivisor X}
    (hLE : ∀ Δ ∈ logCanonicalBoundaries sX n K (QDivisor.toRDivisor A) V, ∀ Γ,
      Δ.coeff Γ ≠ 0 → Γ ∈ Set.range E)
    (hLpoly : MMP.IsRationalPolytope ((fun Δ : RDivisor X => fun j => Δ.coeff (E j)) ''
      logCanonicalBoundaries sX n K (QDivisor.toRDivisor A) V))
    {N : ℕ} (f : Fin N → (Fin r → ℝ) → ℝ) (hf : ∀ i, IsRatAff (f i))
    {κ : Type} [Finite κ] (g : κ → (Fin r → ℝ) → ℝ) (hg : ∀ k, IsRatAff (g k))
    (ν : {C : ProperCurve sY // C.IsContractedBy πY} → (Fin r → ℝ) → ℝ)
    (hν : ∀ C, IsRatAff (ν C))
    (hα : ∀ Δ ∈ logCanonicalBoundaries sX n K (QDivisor.toRDivisor A) V,
      IsCartierCombination (Mori.RationalMap.transformDivisor φ (Divisor.toRDivisor K + Δ)) ↔
        ∀ i, f i (fun j => Δ.coeff (E j)) = 0)
    (hβ : ∀ Δ ∈ logCanonicalBoundaries sX n K (QDivisor.toRDivisor A) V,
      IsCartierCombination (Mori.RationalMap.transformDivisor φ (Divisor.toRDivisor K + Δ)) →
        ((∀ k, 0 ≤ g k (fun j => Δ.coeff (E j))) ↔
          ∀ pD qD : RDivisor Z, IsRCartierPullback p (Divisor.toRDivisor K + Δ) pD →
            IsRCartierPullback q (Mori.RationalMap.transformDivisor φ (Divisor.toRDivisor K + Δ))
              qD → ∀ (G : Mori.PrimeDivisor Z) (P : Mori.PrimeDivisor X),
              Mori.RationalMap.transformPrimeDivisor (X := Z) p.toRationalMap G = some P →
                0 ≤ (pD - qD).coeff G))
    (hγ : ∀ Δ ∈ logCanonicalBoundaries sX n K (QDivisor.toRDivisor A) V,
      IsCartierCombination (Mori.RationalMap.transformDivisor φ (Divisor.toRDivisor K + Δ)) →
        ∀ (C : {C : ProperCurve sY // C.IsContractedBy πY}) (m : ℕ) (s : Fin m → ℝ)
          (L : Fin m → Divisor Y) (x : ℝ),
          IsRIntersectionNumber ℂ sY
            (Mori.RationalMap.transformDivisor φ (Divisor.toRDivisor K + Δ)) s L C.1 x →
          x = ν C (fun j => Δ.coeff (E j))) :
    MMP.IsRationalPolytope ((fun Δ : RDivisor X => fun j => Δ.coeff (E j)) ''
      weakLogCanonicalModelBoundaries sX sY n K π πY φ (QDivisor.toRDivisor A) V) := by
  classical
  have hXv : Mori.IsVariety ℂ sX := hX.toIsVariety
  have hXn : IsNormalVariety ℂ sX := ⟨hXv, inferInstance⟩
  have hXq : Mori.IsQuasiProjectiveVariety ℂ sX :=
    AlgebraicGeometry.IsProjectiveVariety.isQuasiProjectiveVariety ℂ sX
  have hUv : Mori.IsVariety ℂ sU := hU.toIsVariety
  haveI hUq : Mori.IsQuasiProjectiveVariety ℂ sU :=
    AlgebraicGeometry.IsProjectiveVariety.isQuasiProjectiveVariety ℂ sU
  haveI : IsSeparated sU := hUv.toIsSeparated
  haveI : U.IsSeparated := ⟨by
    rw [show (Limits.terminal.from U) = sU ≫ (Limits.terminal.from (Spec (.of ℂ))) from
      Limits.terminal.hom_ext _ _]
    infer_instance⟩
  have hYp : Mori.IsProjectiveVariety ℂ sY :=
    Mori.IsProjectiveVariety.of_isProjective hU hφ.isGrothendieckProjective_target hπY
  have hYn : IsNormalVariety ℂ sY := ⟨hY, inferInstance⟩
  have hYq : Mori.IsQuasiProjectiveVariety ℂ sY :=
    AlgebraicGeometry.IsProjectiveVariety.isQuasiProjectiveVariety ℂ sY
  haveI : IsProper πY := hφ.isGrothendieckProjective_target.isProper
  haveI : IsProper p := hpq.isGrothendieckProjective_fst.isProper
  haveI : IsProper q := hpq.isGrothendieckProjective_snd.isProper
  haveI : IsDominant p := hpq.isBirationalMorphism_fst.isDominant
  haveI : IsDominant q := hpq.isBirationalMorphism_snd.isDominant
  have hZv : Mori.IsVariety ℂ (p ≫ sX) := hpq.isNormalVariety.1
  haveI : IsIntegral Z := hZv.toIsIntegral
  haveI : CompactSpace Z := by
    haveI := hZv.toQuasiCompact
    exact QuasiCompact.compactSpace_of_compactSpace (p ≫ sX)
  have hKcan : K.IsCanonicalDivisor sX n := hΔ₀.2.1
  set Lset := logCanonicalBoundaries sX n K (QDivisor.toRDivisor A) V with hLset
  set Wset := weakLogCanonicalModelBoundaries sX sY n K π πY φ (QDivisor.toRDivisor A) V
    with hWset
  set cv : RDivisor X → (Fin r → ℝ) := fun Δ j => Δ.coeff (E j) with hcv
  -- the sufficient condition for membership in `𝓦`
  have Cl : ∀ Δ ∈ Lset,
      IsRelativelyNef ℂ sY πY (Mori.RationalMap.transformDivisor φ (Divisor.toRDivisor K + Δ)) →
      (∀ k, 0 ≤ g k (cv Δ)) → Δ ∈ Wset := by
    intro Δ hΔ hnef hgk
    have hlp : IsLogPair sX Δ := hΔ.2.1
    have hlc : IsLogCanonical sX n K Δ := hΔ.2.2
    have hKΔ : IsCartierCombination (Divisor.toRDivisor K + Δ) := hlc.2.2.1
    have hcartY : IsCartierCombination
        (Mori.RationalMap.transformDivisor φ (Divisor.toRDivisor K + Δ)) := by
      obtain ⟨m, s, L, hL, hD, -⟩ := hnef
      exact ⟨m, s, L, hL, hD⟩
    obtain ⟨pD, hpD, -⟩ := existsUnique_isRCartierPullback p hKΔ
    obtain ⟨qD, hqD, -⟩ := existsUnique_isRCartierPullback q hcartY
    have hpush : 0 ≤ Mori.RationalMap.transformDivisor (X := Z) p.toRationalMap (pD - qD) :=
      (transformDivisor_nonneg_iff_forall_coeff hXn hZv hpq.isBirationalMorphism_fst _).2
        (fun G P hG => ((hβ Δ hΔ hcartY).1 hgk) pD qD hpD hqD G P hG)
    have hNP := (RationalMap.IsBirationalContractionOver.isNonPositive_of_transformDivisor_nonneg
      hXn hXq hYn hYq hφ hpq hpD hqD hnef hpush).1
    have hwl : RationalMap.IsWeakLogCanonicalModel sX sY π πY n K Δ φ :=
      ⟨hlc, hYq, hNP, hnef⟩
    exact ⟨⟨hΔ, hwl.isPseudoEffectiveOver hU hπ⟩, hwl⟩
  refine isRationalPolytope_of_local hLpoly f hf g hg ν hν ?_ ?_ ?_
  · -- `𝓦` lies in the polytope cut out by the conditions
    rintro _ ⟨Δ, hΔW, rfl⟩
    have hΔL : Δ ∈ Lset := hΔW.1.1
    have hwl := hΔW.2
    have hnef := hwl.isRelativelyNef
    have hcartY : IsCartierCombination
        (Mori.RationalMap.transformDivisor φ (Divisor.toRDivisor K + Δ)) := by
      obtain ⟨m, s, L, hL, hD, -⟩ := hnef
      exact ⟨m, s, L, hL, hD⟩
    refine ⟨⟨Δ, hΔL, rfl⟩, (hα Δ hΔL).1 hcartY, ?_⟩
    refine ((hβ Δ hΔL hcartY).2 fun pD qD hpD hqD G P hG => ?_)
    have := (transformDivisor_nonneg_iff_forall_coeff hXn hZv hpq.isBirationalMorphism_fst
      (pD - qD)).1 (RationalMap.IsNonPositive.transformDivisor_sub_nonneg hXq hYq hKcan hΔL.2.1
        hwl.isNonPositive hpq hpD hqD)
    exact this G P hG
  · -- the functions `ν` are non-negative on `𝓦`
    rintro C _ ⟨Δ, hΔW, rfl⟩
    have hΔL : Δ ∈ Lset := hΔW.1.1
    have hnef := hΔW.2.isRelativelyNef
    obtain ⟨m, s, L, hL, hD, hnefC⟩ := hnef
    have hcartY : IsCartierCombination
        (Mori.RationalMap.transformDivisor φ (Divisor.toRDivisor K + Δ)) := ⟨m, s, L, hL, hD⟩
    choose d hd using fun j => exists_isCartierIntersectionNumber (k := ℂ) C.1 (L j) (hL j)
    have hx : IsRIntersectionNumber ℂ sY
        (Mori.RationalMap.transformDivisor φ (Divisor.toRDivisor K + Δ)) s L C.1
        (∑ j, s j * d j) := ⟨hL, d, hD, hd, rfl⟩
    rw [← hγ Δ hΔL hcartY C m s L _ hx]
    exact hnefC C.1 C.2 _ hx
  · -- local description
    rintro x ⟨⟨Δx, hΔxL, rfl⟩, hxf, hxg⟩
    by_cases hxW : Δx ∈ Wset
    · -- near a point of `𝓦`
      obtain ⟨Ξ₁, hΞc, ι', hfin, Cc, hCc, hcone, ε, hε, hpert⟩ :=
        exists_relativeClosedConeOfCurves_eq_add_hull_of_mem_weakLogCanonicalModelBoundaries
          hX hU hπ hπY hφ hV hA hAq hAπ hΔ₀ hxW
      haveI := Fintype.ofFinite ι'
      refine ⟨Metric.ball (cv Δx) ε, Metric.isOpen_ball, Metric.mem_ball_self hε,
        Finset.univ.image (fun j => (⟨Cc j, hCc j⟩ : {C : ProperCurve sY // C.IsContractedBy πY})),
        ?_⟩
      rintro y ⟨⟨⟨Δ, hΔL, rfl⟩, hyf, hyg⟩, hyO⟩ hynu
      refine ⟨Δ, Cl Δ hΔL ?_ hyg, rfl⟩
      have hcartΔ : IsCartierCombination
          (Mori.RationalMap.transformDivisor φ (Divisor.toRDivisor K + Δ)) := (hα Δ hΔL).2 hyf
      have hclose : ∀ P, |Δ.coeff P - Δx.coeff P| < ε := by
        intro P
        by_cases hP : P ∈ Set.range E
        · obtain ⟨j, rfl⟩ := hP
          have := (dist_pi_lt_iff hε).1 (Metric.mem_ball.1 hyO) j
          rwa [Real.dist_eq] at this
        · have h1 : Δ.coeff P = 0 := by by_contra hne; exact hP (hLE Δ hΔL P hne)
          have h2 : Δx.coeff P = 0 := by by_contra hne; exact hP (hLE Δx hΔxL P hne)
          rw [h1, h2]; simpa using hε
      obtain ⟨H, hH, hHeq⟩ := hpert Δ hΔL hclose hcartΔ
      obtain ⟨m, s, L, hL, hD⟩ := hΞc
      refine (isRelativelyNef_iff_of_relativeClosedConeOfCurves_eq_add_hull hY hUv πY hπY s L hL hD
        Cc hCc (hcone m s L hL hD) hH hHeq).2 ?_
      intro j m' s' N x' hx'
      rw [hγ Δ hΔL hcartΔ ⟨Cc j, hCc j⟩ m' s' N x' hx']
      exact hynu _ (Finset.mem_image.2 ⟨j, Finset.mem_univ _, rfl⟩)
    · -- away from `𝓦`
      have hcartΔx : IsCartierCombination
          (Mori.RationalMap.transformDivisor φ (Divisor.toRDivisor K + Δx)) :=
        (hα Δx hΔxL).2 hxf
      obtain ⟨m, s, L, hL, hD⟩ := hcartΔx
      have hnn : ¬ IsRelativelyNef ℂ sY πY
          (Mori.RationalMap.transformDivisor φ (Divisor.toRDivisor K + Δx)) :=
        fun h => hxW (Cl Δx hΔxL h hxg)
      have hnn' : ¬ ∀ C : ProperCurve sY, C.IsContractedBy πY → ∀ x : ℝ,
          IsRIntersectionNumber ℂ sY
            (Mori.RationalMap.transformDivisor φ (Divisor.toRDivisor K + Δx)) s L C x → 0 ≤ x :=
        fun h => hnn ⟨m, s, L, hL, hD, h⟩
      push Not at hnn'
      obtain ⟨C, hC, x', hx', hneg⟩ := hnn'
      have hcartΔx : IsCartierCombination
          (Mori.RationalMap.transformDivisor φ (Divisor.toRDivisor K + Δx)) := ⟨m, s, L, hL, hD⟩
      have hval : x' = ν ⟨C, hC⟩ (cv Δx) := hγ Δx hΔxL hcartΔx ⟨C, hC⟩ m s L x' hx'
      refine ⟨{y | ν ⟨C, hC⟩ y < 0}, isOpen_lt (hν ⟨C, hC⟩).continuous continuous_const,
        by simpa [← hval] using hneg, {⟨C, hC⟩}, ?_⟩
      rintro y ⟨-, hyO⟩ hy
      exact absurd (hy ⟨C, hC⟩ (Finset.mem_singleton_self _)) (not_le.2 hyO)

end Assemble

section Package

variable {X Y U Z : Scheme.{0}} {sX : X ⟶ Spec (.of ℂ)} {sY : Y ⟶ Spec (.of ℂ)}

/-- **The affine data of the polytope.** On the `ℝ`-Cartier loci of `K_X + Δ` and `K_Y + φ_* Δ`,
`Δ ∈ V_A`, the equations expressing that `K_Y + φ_* Δ` is `ℝ`-Cartier, the coefficients of
`p^*(K_X + Δ) - q^*(K_Y + φ_* Δ)` along the prime divisors of `Z` which are strict transforms
(only finitely many of which are not identically zero) and the intersection numbers
`(K_Y + φ_* Δ) · C` are rational affine functions of the coefficients of `Δ`. -/
private theorem exists_affine_package
    [IsIntegral X] [IsLocallyNoetherian X] [IsNormal X] [CompactSpace X] [LocallyOfFiniteType sX]
    [IsIntegral Y] [IsLocallyNoetherian Y] [IsNormal Y] [CompactSpace Y]
    [LocallyOfFiniteType sY] [QuasiCompact sY] [IsLocallyNoetherian Z] [IsNormal Z]
    (hX : Mori.IsProjectiveVariety ℂ sX) (hY : Mori.IsVariety ℂ sY)
    {π : X ⟶ U} {πY : Y ⟶ U}
    {n : ℕ} {K : Divisor X} {A : QDivisor X}
    {p' : ℕ} {D₀ : QDivisor X} {D : Fin p' → QDivisor X} {V : Set (RDivisor X)}
    (hV : V = Set.range fun t : Fin p' → ℝ =>
      QDivisor.toRDivisor D₀ + ∑ i, t i • QDivisor.toRDivisor (D i))
    {Δ₀ : RDivisor X} (hΔ₀ : IsKawamataLogTerminal sX n K Δ₀) {φ : X.RationalMap Y}
    (hφ : RationalMap.IsBirationalContractionOver π πY φ)
    {p : Z ⟶ X} {q : Z ⟶ Y} (hpq : IsCommonResolution sX sY φ p q)
    {r : ℕ} {E : Fin r → Mori.PrimeDivisor X} (hEinj : Function.Injective E)
    (hAE : ∀ Γ, A.coeff Γ ≠ 0 → Γ ∈ Set.range E)
    (hD₀E : ∀ Γ, D₀.coeff Γ ≠ 0 → Γ ∈ Set.range E)
    (hDE : ∀ i Γ, (D i).coeff Γ ≠ 0 → Γ ∈ Set.range E)
    (hne : ∃ Δw ∈ logCanonicalBoundaries sX n K (QDivisor.toRDivisor A) V,
      IsCartierCombination (Mori.RationalMap.transformDivisor φ (Divisor.toRDivisor K + Δw))) :
    ∃ (N : ℕ) (f : Fin N → (Fin r → ℝ) → ℝ) (_ : ∀ i, IsRatAff (f i))
      (κ : Type) (_ : Finite κ) (g : κ → (Fin r → ℝ) → ℝ) (_ : ∀ k, IsRatAff (g k))
      (ν : {C : ProperCurve sY // C.IsContractedBy πY} → (Fin r → ℝ) → ℝ)
      (_ : ∀ C, IsRatAff (ν C)),
      (∀ Δ ∈ logCanonicalBoundaries sX n K (QDivisor.toRDivisor A) V,
        IsCartierCombination (Mori.RationalMap.transformDivisor φ (Divisor.toRDivisor K + Δ)) ↔
          ∀ i, f i (fun j => Δ.coeff (E j)) = 0) ∧
      (∀ Δ ∈ logCanonicalBoundaries sX n K (QDivisor.toRDivisor A) V,
        IsCartierCombination (Mori.RationalMap.transformDivisor φ (Divisor.toRDivisor K + Δ)) →
          ((∀ k, 0 ≤ g k (fun j => Δ.coeff (E j))) ↔
            ∀ pD qD : RDivisor Z, IsRCartierPullback p (Divisor.toRDivisor K + Δ) pD →
              IsRCartierPullback q (Mori.RationalMap.transformDivisor φ (Divisor.toRDivisor K + Δ))
                qD → ∀ (G : Mori.PrimeDivisor Z) (P : Mori.PrimeDivisor X),
                Mori.RationalMap.transformPrimeDivisor (X := Z) p.toRationalMap G = some P →
                  0 ≤ (pD - qD).coeff G)) ∧
      (∀ Δ ∈ logCanonicalBoundaries sX n K (QDivisor.toRDivisor A) V,
        IsCartierCombination (Mori.RationalMap.transformDivisor φ (Divisor.toRDivisor K + Δ)) →
          ∀ (C : {C : ProperCurve sY // C.IsContractedBy πY}) (m : ℕ) (s : Fin m → ℝ)
            (L : Fin m → Divisor Y) (x : ℝ),
            IsRIntersectionNumber ℂ sY
              (Mori.RationalMap.transformDivisor φ (Divisor.toRDivisor K + Δ)) s L C.1 x →
            x = ν C (fun j => Δ.coeff (E j))) := by
  classical
  have hXv : Mori.IsVariety ℂ sX := hX.toIsVariety
  have hXn : IsNormalVariety ℂ sX := ⟨hXv, inferInstance⟩
  have hYn : IsNormalVariety ℂ sY := ⟨hY, inferInstance⟩
  haveI : IsDominant p := hpq.isBirationalMorphism_fst.isDominant
  haveI : IsDominant q := hpq.isBirationalMorphism_snd.isDominant
  have hZv : Mori.IsVariety ℂ (p ≫ sX) := hpq.isNormalVariety.1
  haveI : IsIntegral Z := hZv.toIsIntegral
  haveI : CompactSpace Z := by
    haveI := hZv.toQuasiCompact
    exact QuasiCompact.compactSpace_of_compactSpace (p ≫ sX)
  have hKcan : K.IsCanonicalDivisor sX n := hΔ₀.2.1
  have hKY : Divisor.IsCanonicalDivisor sY n (Mori.RationalMap.transformDivisor φ K) :=
    isCanonicalDivisor_transformDivisor_aux hXn hYn hφ hpq hKcan
  set KY : Divisor Y := Mori.RationalMap.transformDivisor φ K with hKYdef
  have hKYeq : ∀ Δ : RDivisor X, Mori.RationalMap.transformDivisor φ (Divisor.toRDivisor K + Δ) =
      Divisor.toRDivisor KY + Mori.RationalMap.transformDivisor φ Δ := by
    intro Δ
    rw [map_add, transformDivisor_toRDivisor_aux]
  obtain ⟨σ, hσ⟩ := exists_sigma hXv hYn hφ
  set Lset := logCanonicalBoundaries sX n K (QDivisor.toRDivisor A) V with hLset
  set cv : RDivisor X → (Fin r → ℝ) := fun Δ j => Δ.coeff (E j) with hcv
  -- the affine subspaces `V_A` and `φ_* V_A`
  set D₀A : QDivisor X := A + D₀ with hD₀A
  set VA : Set (RDivisor X) := Set.range fun t : Fin p' → ℝ =>
    QDivisor.toRDivisor D₀A + ∑ i, t i • QDivisor.toRDivisor (D i) with hVA
  set VY : Set (RDivisor Y) := Set.range fun t : Fin p' → ℝ =>
    QDivisor.toRDivisor (Mori.RationalMap.transformDivisor φ D₀A) +
      ∑ i, t i • QDivisor.toRDivisor (Mori.RationalMap.transformDivisor φ (D i)) with hVY
  have hVArat : RDivisor.IsRationalAffineSubspace VA := ⟨p', D₀A, D, rfl⟩
  have hVYrat : RDivisor.IsRationalAffineSubspace VY :=
    ⟨p', Mori.RationalMap.transformDivisor φ D₀A,
      fun i => Mori.RationalMap.transformDivisor φ (D i), rfl⟩
  have hlin : ∀ t : Fin p' → ℝ,
      Mori.RationalMap.transformDivisor φ (QDivisor.toRDivisor D₀A +
        ∑ i, t i • QDivisor.toRDivisor (D i)) =
      QDivisor.toRDivisor (Mori.RationalMap.transformDivisor φ D₀A) +
        ∑ i, t i • QDivisor.toRDivisor (Mori.RationalMap.transformDivisor φ (D i)) := by
    intro t
    simp only [← Mori.RationalMap.transformDivisorₗ_apply ℝ, map_add, map_sum, map_smul]
    simp only [Mori.RationalMap.transformDivisorₗ_apply, transformDivisor_toRDivisor_rat_aux]
  have hφVA : ∀ Δ ∈ VA, Mori.RationalMap.transformDivisor φ Δ ∈ VY := by
    rintro _ ⟨t, rfl⟩
    exact ⟨t, (hlin t).symm⟩
  have hVY_eq : ∀ Γ ∈ VY, ∃ B ∈ VA, Γ = Mori.RationalMap.transformDivisor φ B := by
    rintro _ ⟨t, rfl⟩
    exact ⟨_, ⟨t, rfl⟩, (hlin t).symm⟩
  have hLVA : ∀ Δ ∈ Lset, Δ ∈ VA := by
    intro Δ hΔ
    obtain ⟨B, hB, hBeq⟩ := Set.mem_vadd_set.1 hΔ.1
    have hΔeq : Δ = QDivisor.toRDivisor A + B := by rw [← hBeq]; rfl
    have hBV : B ∈ V := hB.1
    rw [hV] at hBV
    obtain ⟨t, rfl⟩ := hBV
    refine ⟨t, ?_⟩
    rw [hΔeq]
    beta_reduce
    rw [hD₀A, map_add, add_assoc]
  have hVAE : ∀ B ∈ VA, ∀ Γ, B.coeff Γ ≠ 0 → Γ ∈ Set.range E := by
    rintro _ ⟨t, rfl⟩ Γ hΓ
    by_contra hnot
    apply hΓ
    have h1 : A Γ = 0 := by
      by_contra h; exact hnot (hAE Γ (by rwa [DivisorWithCoeffs.coeff_apply]))
    have h2 : D₀ Γ = 0 := by
      by_contra h; exact hnot (hD₀E Γ (by rwa [DivisorWithCoeffs.coeff_apply]))
    have h3 : ∀ i, D i Γ = 0 := fun i => by
      by_contra h; exact hnot (hDE i Γ (by rwa [DivisorWithCoeffs.coeff_apply]))
    simp [DivisorWithCoeffs.coeff_apply, hD₀A, Finsupp.finset_sum_apply, h1, h2, h3,
      QDivisor.coeff_toRDivisor]
    show ((A Γ : ℚ) : ℝ) + ((D₀ Γ : ℚ) : ℝ) + ∑ x, t x * ((D x Γ : ℚ) : ℝ) = 0
    simp [h1, h2, h3]
  have hLsupp : ∀ Δ ∈ Lset, ∀ Γ, Δ.coeff Γ ≠ 0 → Γ ∈ Set.range E :=
    fun Δ hΔ => hVAE Δ (hLVA Δ hΔ)
  -- the Cartier loci
  obtain ⟨Δw, hΔwL, hΔwcart⟩ := hne
  have hΔwlc : IsLogCanonical sX n K Δw := hΔwL.2.2
  set SX : Set (RDivisor X) :=
    {B ∈ VA | IsCartierCombination (Divisor.toRDivisor K + B)} with hSXdef
  set CY : Set (RDivisor Y) :=
    {B ∈ VY | IsCartierCombination (Divisor.toRDivisor KY + B)} with hCYdef
  have hSXne : Δw ∈ SX := ⟨hLVA Δw hΔwL, hΔwlc.2.2.1⟩
  have hSX : RDivisor.IsRationalAffineSubspace SX := by
    rcases RDivisor.IsRationalAffineSubspace.eq_empty_or_isRationalAffineSubspace_sep hXn hKcan
      hVArat with h | h
    · rw [hSXdef, h] at hSXne; exact absurd hSXne (Set.notMem_empty _)
    · exact h
  have hCne : Mori.RationalMap.transformDivisor φ Δw ∈ CY := by
    refine ⟨hφVA _ (hLVA Δw hΔwL), ?_⟩
    rw [← hKYeq]; exact hΔwcart
  have hC : RDivisor.IsRationalAffineSubspace CY := by
    rcases RDivisor.IsRationalAffineSubspace.eq_empty_or_isRationalAffineSubspace_sep hYn hKY
      hVYrat with h | h
    · rw [hCYdef, h] at hCne; exact absurd hCne (Set.notMem_empty _)
    · exact h
  -- the finite sets of prime divisors
  set PX : Finset (Mori.PrimeDivisor X) := Finset.univ.image E with hPX
  have hSXQ : ∀ Γ ∈ SX, Γ.support ⊆ PX := by
    intro Γ hΓ P hP
    have hne0 : Γ.coeff P ≠ 0 := by
      rw [DivisorWithCoeffs.coeff_apply]; exact Finsupp.mem_support_iff.1 hP
    obtain ⟨j, rfl⟩ := hVAE Γ hΓ.1 P hne0
    exact Finset.mem_image.2 ⟨j, Finset.mem_univ _, rfl⟩
  have hσinj : Function.Injective σ := by
    intro Q Q' h
    have h1 := (hσ Q).1
    have h2 := (hσ Q').1
    rw [h] at h1
    exact Option.some.inj (h1.symm.trans h2)
  have hfin : {Q | σ Q ∈ Set.range E}.Finite := (Set.finite_range E).preimage hσinj.injOn
  set 𝒬 : Finset (Mori.PrimeDivisor Y) := hfin.toFinset with h𝒬
  have hmem𝒬 : ∀ Q, Q ∈ 𝒬 ↔ σ Q ∈ Set.range E := fun Q => by simp [h𝒬]
  have hsuppY : ∀ B : RDivisor X, (∀ Γ, B.coeff Γ ≠ 0 → Γ ∈ Set.range E) → ∀ Q,
      (Mori.RationalMap.transformDivisor φ B).coeff Q ≠ 0 → Q ∈ 𝒬 := by
    intro B hB Q hQ
    rw [(hσ Q).2 B] at hQ
    exact (hmem𝒬 Q).2 (hB _ hQ)
  have hCQ : ∀ Γ ∈ CY, ∀ Q, Γ.coeff Q ≠ 0 → Q ∈ 𝒬 := by
    intro Γ hΓ Q hQ
    obtain ⟨B, hB, rfl⟩ := hVY_eq Γ hΓ.1
    exact hsuppY B (hVAE B hB) Q hQ
  have hCQ' : ∀ Γ ∈ CY, Γ.support ⊆ 𝒬 := fun Γ hΓ P hP =>
    hCQ Γ hΓ P (by rw [DivisorWithCoeffs.coeff_apply]; exact Finsupp.mem_support_iff.1 hP)
  -- the Cartier condition on `Y` as rational affine equations
  obtain ⟨N, a, c, hac⟩ := exists_eqs_of_isRAS hC 𝒬 hCQ
  choose d hd using fun k => exists_ratAffineForm_sum_coeff hEinj 𝒬 σ (a k) (c k)
  have hcoef : ∀ Δ ∈ Lset, ∀ k, ∑ Q ∈ 𝒬, (a k Q : ℝ) *
      (Mori.RationalMap.transformDivisor φ Δ).coeff Q + (c k : ℝ) =
      ratAffineForm (d k) (cv Δ) := by
    intro Δ hΔ k
    rw [← hd k Δ (hLsupp Δ hΔ)]
    congr 1
    exact Finset.sum_congr rfl fun Q _ => by rw [(hσ Q).2 Δ]
  have hLCY : ∀ Δ ∈ Lset, IsCartierCombination
      (Mori.RationalMap.transformDivisor φ (Divisor.toRDivisor K + Δ)) ↔
        Mori.RationalMap.transformDivisor φ Δ ∈ CY := by
    intro Δ hΔ
    rw [hKYeq]
    exact ⟨fun h => ⟨hφVA _ (hLVA Δ hΔ), h⟩, fun h => h.2⟩
  have hα : ∀ Δ ∈ Lset, IsCartierCombination
      (Mori.RationalMap.transformDivisor φ (Divisor.toRDivisor K + Δ)) ↔
        ∀ k, ratAffineForm (d k) (cv Δ) = 0 := by
    intro Δ hΔ
    rw [hLCY Δ hΔ]
    have hsup := hsuppY Δ (hLsupp Δ hΔ)
    rw [hac _ hsup]
    exact forall_congr' fun k => by rw [hcoef Δ hΔ k]
  -- intersection numbers
  have hCcart : ∀ Γ ∈ CY, IsCartierCombination (Divisor.toRDivisor KY + Γ) := fun Γ hΓ => hΓ.2
  have hint : ∀ C : ProperCurve sY, ∃ (c₀ : ℚ) (cc : Mori.PrimeDivisor Y → ℚ), ∀ Γ ∈ CY,
      ∀ (m : ℕ) (s : Fin m → ℝ) (L : Fin m → Divisor Y) (x : ℝ),
        IsRIntersectionNumber ℂ sY (Divisor.toRDivisor KY + Γ) s L C x →
          x = c₀ + ∑ P ∈ 𝒬, (cc P : ℝ) * Γ.coeff P := fun C =>
    RDivisor.IsRationalAffineSubspace.exists_rat_eq_add_sum_coeff_of_isRIntersectionNumber sY KY
      𝒬 hC hCQ hCcart C
  choose c₀ cc hcc using hint
  choose dν hdν using fun C : ProperCurve sY =>
    exists_ratAffineForm_sum_coeff hEinj 𝒬 σ (cc C) (c₀ C)
  have hγ : ∀ Δ ∈ Lset, IsCartierCombination
      (Mori.RationalMap.transformDivisor φ (Divisor.toRDivisor K + Δ)) →
        ∀ (C : {C : ProperCurve sY // C.IsContractedBy πY}) (m : ℕ) (s : Fin m → ℝ)
          (L : Fin m → Divisor Y) (x : ℝ),
          IsRIntersectionNumber ℂ sY
            (Mori.RationalMap.transformDivisor φ (Divisor.toRDivisor K + Δ)) s L C.1 x →
          x = ratAffineForm (dν C.1) (cv Δ) := by
    intro Δ hΔ hcart C m s L x hx
    have hmem := (hLCY Δ hΔ).1 hcart
    rw [hKYeq] at hx
    rw [hcc C.1 _ hmem m s L x hx, ← hdν C.1 Δ (hLsupp Δ hΔ), add_comm]
    congr 1
    exact Finset.sum_congr rfl fun Q _ => by rw [(hσ Q).2 Δ]
  -- the non-positivity conditions
  set 𝒯 : Set (RDivisor X) :=
    {Δ | Δ ∈ SX ∧ Mori.RationalMap.transformDivisor φ Δ ∈ CY} with h𝒯
  have hLT : ∀ Δ ∈ Lset, IsCartierCombination
      (Mori.RationalMap.transformDivisor φ (Divisor.toRDivisor K + Δ)) → Δ ∈ 𝒯 := by
    intro Δ hΔ hcart
    exact ⟨⟨hLVA Δ hΔ, hΔ.2.2.2.2.1⟩, (hLCY Δ hΔ).1 hcart⟩
  have hex : ∀ Δ ∈ 𝒯, ∃ pD qD : RDivisor Z,
      IsRCartierPullback p (Divisor.toRDivisor K + Δ) pD ∧
      IsRCartierPullback q (Mori.RationalMap.transformDivisor φ (Divisor.toRDivisor K + Δ)) qD := by
    intro Δ hΔ
    have hc2 : IsCartierCombination
        (Mori.RationalMap.transformDivisor φ (Divisor.toRDivisor K + Δ)) := by
      rw [hKYeq]; exact hΔ.2.2
    obtain ⟨pD, hp, -⟩ := existsUnique_isRCartierPullback p hΔ.1.2
    obtain ⟨qD, hq, -⟩ := existsUnique_isRCartierPullback q hc2
    exact ⟨pD, qD, hp, hq⟩
  have hcoefG : ∀ G : Mori.PrimeDivisor Z, ∃ dG : (Fin r → ℚ) × ℚ, ∀ Δ ∈ 𝒯,
      ∀ pD qD : RDivisor Z, IsRCartierPullback p (Divisor.toRDivisor K + Δ) pD →
      IsRCartierPullback q (Mori.RationalMap.transformDivisor φ (Divisor.toRDivisor K + Δ)) qD →
        (pD - qD).coeff G = ratAffineForm dG (cv Δ) := by
    intro G
    obtain ⟨aX, cX, hX'⟩ :=
      RDivisor.IsRationalAffineSubspace.exists_rat_coeff_isRCartierPullback_sub_eq (Q := PX) hSX
        hSXQ K (fun Γ hΓ => hΓ.2) p (0 : Divisor Z) G
    obtain ⟨aY, cY, hY'⟩ :=
      RDivisor.IsRationalAffineSubspace.exists_rat_coeff_isRCartierPullback_sub_eq (Q := 𝒬) hC
        hCQ' KY (fun Γ hΓ => hΓ.2) q (0 : Divisor Z) G
    obtain ⟨dX, hdX⟩ := exists_ratAffineForm_sum_coeff hEinj PX id (fun P => aX P) cX
    obtain ⟨dY, hdY⟩ := exists_ratAffineForm_sum_coeff hEinj 𝒬 σ aY cY
    refine ⟨(dX.1 - dY.1, dX.2 - dY.2), fun Δ hΔ pD qD hp hq => ?_⟩
    have hΔsupp := hVAE Δ hΔ.1.1
    have h1 := hX' Δ hΔ.1 pD hp
    have h2 := hY' _ hΔ.2 qD (by rw [← hKYeq]; exact hq)
    simp only [map_zero, sub_zero] at h1 h2
    rw [ratAffineForm_sub, ← hdX Δ hΔsupp, ← hdY Δ hΔsupp]
    have e : (pD - qD).coeff G = pD.coeff G - qD.coeff G := by
      simp [DivisorWithCoeffs.coeff_apply]
    rw [e, h1, h2]
    congr 2
    exact Finset.sum_congr rfl fun Q _ => by rw [(hσ Q).2 Δ]
  choose dG hdG using hcoefG
  have hexs := hex
  choose! pDf qDf hpDf hqDf using hex
  obtain ⟨F, hFS, hFd⟩ := exists_finset_forall_ratAffineForm_eq_zero (cv '' 𝒯)
  obtain ⟨s', hs'T, hs'F⟩ := Finset.subset_set_image_iff.1 hFS
  set 𝒢 : Finset (Mori.PrimeDivisor Z) :=
    s'.biUnion fun Δ => (pDf Δ - qDf Δ).support with h𝒢
  have hvan : ∀ G ∉ 𝒢, ∀ Δ ∈ 𝒯, ∀ pD qD : RDivisor Z,
      IsRCartierPullback p (Divisor.toRDivisor K + Δ) pD →
      IsRCartierPullback q (Mori.RationalMap.transformDivisor φ (Divisor.toRDivisor K + Δ)) qD →
        (pD - qD).coeff G = 0 := by
    intro G hG Δ hΔ pD qD hp hq
    have h0 : ratAffineForm (dG G) (cv Δ) = 0 := by
      refine hFd (dG G) (fun x hx => ?_) _ ⟨Δ, hΔ, rfl⟩
      rw [← hs'F] at hx
      obtain ⟨Δ', hΔ's, rfl⟩ := Finset.mem_image.1 hx
      rw [← hdG G Δ' (hs'T hΔ's) _ _ (hpDf Δ' (hs'T hΔ's)) (hqDf Δ' (hs'T hΔ's))]
      have : G ∉ (pDf Δ' - qDf Δ').support := fun h => hG (Finset.mem_biUnion.2 ⟨Δ', hΔ's, h⟩)
      rw [DivisorWithCoeffs.coeff_apply]
      exact Finsupp.notMem_support_iff.1 this
    rw [hdG G Δ hΔ pD qD hp hq]; exact h0
  set 𝒢f : Finset (Mori.PrimeDivisor Z) := 𝒢.filter fun G => ∃ P,
    Mori.RationalMap.transformPrimeDivisor (X := Z) p.toRationalMap G = some P with h𝒢f
  refine ⟨N, fun k => ratAffineForm (d k), fun k => ⟨_, rfl⟩, {G // G ∈ 𝒢f}, inferInstance,
    fun G => ratAffineForm (dG G.1), fun G => ⟨_, rfl⟩, fun C => ratAffineForm (dν C.1),
    fun C => ⟨_, rfl⟩, hα, ?_, hγ⟩
  intro Δ hΔ hcart
  have hΔT := hLT Δ hΔ hcart
  constructor
  · intro hg pD qD hp hq G P hGP
    by_cases hG : G ∈ 𝒢
    · have hGf : G ∈ 𝒢f := Finset.mem_filter.2 ⟨hG, P, hGP⟩
      have := hg ⟨G, hGf⟩
      rw [hdG G Δ hΔT pD qD hp hq]; exact this
    · rw [hvan G hG Δ hΔT pD qD hp hq]
  · intro H G
    obtain ⟨hG, P, hGP⟩ := Finset.mem_filter.1 G.2
    obtain ⟨pD, qD, hp, hq⟩ := hexs Δ hΔT
    have := H pD qD hp hq G.1 P hGP
    rw [hdG G.1 Δ hΔT pD qD hp hq] at this
    exact this

end Package

/-- The empty set is a rational polytope. -/
private theorem isRationalPolytope_empty {X : Scheme.{0}} :
    RDivisor.IsRationalPolytope (∅ : Set (RDivisor X)) := by
  refine ⟨0, Fin.elim0, fun i => i.elim0, fun D hD => absurd hD (Set.notMem_empty _), ?_⟩
  rw [Set.image_empty]
  refine ⟨⟨∅, {(fun _ => 0, -1)}, ?_⟩, Bornology.isBounded_empty⟩
  ext x
  simp [ratAffineForm]

/-- **The weak log canonical models form a rational polytope.** Let `π : X ⟶ U` be a morphism
over `ℂ` of normal projective complex varieties, `V` a rational affine subspace of the `ℝ`-divisors
on `X`, `A` an effective `π`-ample `ℚ`-Cartier `ℚ`-divisor, and `K` a canonical divisor of the
`n`-dimensional variety `X` such that `(X, Δ₀)` is klt. Let `φ : X ⤏ Y` be a birational
contraction over `U` onto a normal complex variety `Y`, along `π_Y : Y ⟶ U` over `ℂ`. Then the
set `weakLogCanonicalModelBoundaries` of log canonical boundaries `Δ ∈ A + V` for which `K + Δ`
is pseudo-effective over `U` and `φ` is a weak log canonical model of `K + Δ` over `U` is a
rational polytope. -/
@[mmp "thm_bcv_polytopal_weak_models"]
public theorem isRationalPolytope_weakLogCanonicalModelBoundaries
    {X Y U : Scheme.{0}} {sX : X ⟶ Spec (.of ℂ)} {sY : Y ⟶ Spec (.of ℂ)}
    {sU : U ⟶ Spec (.of ℂ)} [IsIntegral X] [IsLocallyNoetherian X] [IsNormal X]
    [CompactSpace X] [LocallyOfFiniteType sX] [IsLocallyNoetherian Y] [IsNormal Y] [IsNormal U]
    (hX : Mori.IsProjectiveVariety ℂ sX) (hY : Mori.IsVariety ℂ sY)
    (hU : Mori.IsProjectiveVariety ℂ sU) {π : X ⟶ U} {πY : Y ⟶ U} (hπ : π ≫ sU = sX)
    (hπY : πY ≫ sU = sY) {V : Set (RDivisor X)} (hV : RDivisor.IsRationalAffineSubspace V)
    {A : QDivisor X} (hA : A.IsEffective) (hAq : A.IsQCartier)
    (hAπ : IsRelativelyAmple π (QDivisor.toRDivisor A)) {n : ℕ} {K : Divisor X}
    {Δ₀ : RDivisor X} (hΔ₀ : IsKawamataLogTerminal sX n K Δ₀) {φ : X.RationalMap Y}
    (hφ : RationalMap.IsBirationalContractionOver π πY φ) :
    RDivisor.IsRationalPolytope
      (weakLogCanonicalModelBoundaries sX sY n K π πY φ (QDivisor.toRDivisor A) V) := by
  classical
  by_cases hW0 : weakLogCanonicalModelBoundaries sX sY n K π πY φ (QDivisor.toRDivisor A) V = ∅
  · rw [hW0]; exact isRationalPolytope_empty
  obtain ⟨Δw, hΔw⟩ := Set.nonempty_iff_ne_empty.2 hW0
  have hXv : Mori.IsVariety ℂ sX := hX.toIsVariety
  have hXn : IsNormalVariety ℂ sX := ⟨hXv, inferInstance⟩
  have hXq : Mori.IsQuasiProjectiveVariety ℂ sX :=
    AlgebraicGeometry.IsProjectiveVariety.isQuasiProjectiveVariety ℂ sX
  haveI hUq : Mori.IsQuasiProjectiveVariety ℂ sU :=
    AlgebraicGeometry.IsProjectiveVariety.isQuasiProjectiveVariety ℂ sU
  have hYn : IsNormalVariety ℂ sY := ⟨hY, inferInstance⟩
  haveI : IsIntegral Y := hY.toIsIntegral
  haveI : LocallyOfFiniteType sY := hY.toLocallyOfFiniteType
  haveI : QuasiCompact sY := hY.toQuasiCompact
  haveI : CompactSpace Y := QuasiCompact.compactSpace_of_compactSpace sY
  haveI : IsDominant π := hΔw.1.2.isDominant
  obtain ⟨Z, p, q, hpq, -, hLN, hN, -, -⟩ :=
    MMP.Mori.RationalMap.IsBirational.exists_isCommonResolution_isRelativelyAmpleCartier_neg
      sU hXn hYn hφ.isGrothendieckProjective hφ.isGrothendieckProjective_target hπ hπY
      hφ.isBirational hφ.isOver
  haveI := hLN
  haveI := hN
  have hV' := hV
  obtain ⟨p', D₀, D, hVeq⟩ := hV
  obtain ⟨r, E, hEinj, hAE, hD₀E, hDE, hLE, hLpoly⟩ :=
    exists_coeff_isRationalPolytope_logCanonicalBoundaries hXq D₀ D hVeq n K A
  have hne : ∃ Δw ∈ logCanonicalBoundaries sX n K (QDivisor.toRDivisor A) V,
      IsCartierCombination (Mori.RationalMap.transformDivisor φ (Divisor.toRDivisor K + Δw)) := by
    obtain ⟨m, s, L, hL, hD, -⟩ := hΔw.2.isRelativelyNef
    exact ⟨Δw, hΔw.1.1, ⟨m, s, L, hL, hD⟩⟩
  obtain ⟨N, f, hf, κ, hκ, g, hg, ν, hν, hα, hβ, hγ⟩ :=
    exists_affine_package hX hY hVeq hΔ₀ hφ hpq hEinj hAE hD₀E hDE hne
  haveI := hκ
  have key := isRationalPolytope_coeff_image_weak hX hY hU hπ hπY hV' hA hAq hAπ hΔ₀ hφ hpq hLE
    hLpoly f hf g hg ν hν hα hβ hγ
  exact ⟨r, E, hEinj, fun Δ hΔ => hLE Δ hΔ.1.1, key⟩

end MMP.BCHM
