module

public import Mathlib
public import MMP.Attr
public import MMP.AlgebraicGeometry.Singularities.PairClasses
public import MMP.AlgebraicGeometry.Singularities.KltCrepantCoefficients
public import MMP.AlgebraicGeometry.Singularities.KltOneResolution
public import MMP.AlgebraicGeometry.Divisor.SmallAffineMovingDivisors
public import MMP.AlgebraicGeometry.MMP.Fourfold.ElementaryAlgebra
public import MMP.AlgebraicGeometry.Resolution.Principalization.SimultaneousLogResolution
public import MMP.AlgebraicGeometry.Singularities.DiscrepancyProperties
public import MMP.AlgebraicGeometry.Resolution.Surface.ExceptionalLocus
public import MMP.AlgebraicGeometry.SpreadingOut.CanonicalDivisor

/-!
# A real klt boundary is a convex combination of rational klt boundaries

Let `X` be a normal variety (not necessarily `ℚ`-factorial) with canonical divisor `K`, let
`(X, Δ)` be a klt pair with `Δ` an `ℝ`-divisor, and let `G ≤ Δ` be an effective `ℚ`-divisor.
Identify an `ℝ`-divisor supported on the prime components `P₁, …, P_r` of `Δ` with its coefficient
vector in `ℝ^r`, and let `W ⊆ ℝ^r` be the smallest rational affine subspace containing the
coefficient vector of `Δ`. Then `Δ = ∑ⱼ rⱼ Δⱼ` is a convex combination, with all `rⱼ > 0`, of
finitely many effective `ℚ`-divisors `Δⱼ` with coefficient vectors in `W`, such that
`G ≤ Δⱼ`, `Supp Δⱼ ⊆ Supp Δ`, `K + Δⱼ` is `ℚ`-Cartier and `(X, Δⱼ)` is klt.

## Main results

* `IsKawamataLogTerminal.exists_rat_klt_convexCombination`: the decomposition of a real klt
  boundary into rational klt boundaries.

## Implementation notes

The smallest rational affine subspace `W` of `ℝ^r` containing a point `b` is the common solution
set of all rational affine equations `∑ᵢ λᵢ cᵢ = μ` (`λᵢ, μ ∈ ℚ`) satisfied by `b`: every rational
affine subspace is cut out by finitely many such equations. Membership of the coefficient vector
of `Δⱼ` in `W` is therefore stated as: every rational affine relation among the coefficients of
`Δ` along its components also holds for the coefficients of `Δⱼ`. Since `Supp Δⱼ ⊆ Supp Δ`,
the sums over the components of `Δ` see all the coefficients of `Δⱼ`. The containment of
supports is stated as the containment of the finite sets of components.

The base field is any field of characteristic zero, over which log resolutions exist
(`exists_isLogResolution_isProjectiveMorphism`).

For a coefficient vector `c`, write `B_c` for the divisor `∑ᵢ cᵢ Pᵢ`. The vectors `c` for which
`K + B_c` is `ℚ`-Cartier form a rational affine subspace through the coefficient vector of `Δ`,
parametrized as `c(t) = b⁰ + ∑ⱼ tⱼ wⱼ` with `b⁰` and the `wⱼ` rational. The decomposition is
constructed in the parameters `t` rather than in the coefficients themselves. The rational affine
relations among the coefficients of `Δ` become rational affine relations among `t`, and the
parameters of the `Δⱼ` are confined to the smallest rational affine subspace through the parameter
of `Δ`. These parameters are the corners of a rational box around the parameter of `Δ`, inside the
rational polyhedron on which the coefficients lie between those of `G` and a margin below `1`, and
on which the coefficients of `f^*(K + B_c) - K_Y` along the exceptional divisors of a fixed log
resolution `f : Y ⟶ X` stay below `1`. Every coefficient of `Δⱼ` is bounded below by a positive
rational, so that `f` is also a log resolution of each `(X, Δⱼ)`.
-/

universe u

open CategoryTheory AlgebraicGeometry

namespace MMP.Flips

open MMP.Mori

section Geometry

variable {k : Type u} [Field k] {X : Scheme.{u}} {sX : X ⟶ Spec (.of k)} [IsIntegral X]
  [IsLocallyNoetherian X] [IsNormal X] [LocallyOfFiniteType sX]

/-- For a prime divisor `E` of `Y` that is not exceptional over `X`, the coefficient of the
inverse birational transform `f⁻¹_* D` along `E` is the coefficient of `D` along a fixed prime
divisor `P` of `X`. -/
private theorem exists_birationalInverseTransform_apply_eq (hX : IsNormalVariety k sX) {n : ℕ}
    (hn : topologicalKrullDim X = n) {Y : Scheme.{u}} (f : Y ⟶ X) [IsProper f]
    (hY : IsNormalVariety k (f ≫ sX)) (hf : IsBirationalMorphism f) [IsIntegral Y]
    {E : Mori.PrimeDivisor Y} (hE : ¬ IsExceptionalPrimeDivisor sX f E) :
    ∃ P : Mori.PrimeDivisor X, ∀ D : RDivisor X, birationalInverseTransform f hf D E = D P := by
  have : IsSeparated sX := hX.1.toIsSeparated
  have : IsSeparated (f ≫ sX) := hY.1.toIsSeparated
  have : IsSeparated (X ↘ ⊤_ Scheme) := by
    rw [show (X ↘ ⊤_ Scheme) = sX ≫ (Spec (.of k) ↘ ⊤_ Scheme) from
      Limits.terminal.hom_ext _ _]
    infer_instance
  have : IsSeparated (Y ↘ ⊤_ Scheme) := by
    rw [show (Y ↘ ⊤_ Scheme) = (f ≫ sX) ≫ (Spec (.of k) ↘ ⊤_ Scheme) from
      Limits.terminal.hom_ext _ _]
    infer_instance
  obtain ⟨P, hP, -⟩ := exists_primeDivisor_of_not_isExceptionalPrimeDivisor hX hn f hY hf hE
  refine ⟨P, fun D => ?_⟩
  exact MMP.Positivity.mapPrimeDivisors_apply_of_forall_eq
    (transformPrimeDivisor_inverse_of_map_genericPoint_eq hX f hY.1 hf hP)
    (fun P' hP' => AlgebraicGeometry.PrimeDivisor.genericPoint_injective
      ((map_genericPoint_eq_of_transformPrimeDivisor_inverse hf hP').symm.trans hP)) D

/-- A log resolution of `(X, Δ)` is a log resolution of `(X, D)` for every boundary `D` with the
same components as `Δ`. -/
private theorem isLogResolution_of_forall_coeff_ne_zero_iff [CharZero k] [CompactSpace X]
    (hX : IsNormalVariety k sX) {n : ℕ} (hn : topologicalKrullDim X = n) {Δ D : RDivisor X}
    {Y : Scheme.{u}} {f : Y ⟶ X} (hres : IsLogResolution sX Δ f) (hD : IsBoundary D)
    (hsupp : ∀ P, D.coeff P ≠ 0 ↔ Δ.coeff P ≠ 0) : IsLogResolution sX D f := by
  obtain ⟨hlv, hYvar, hYsm, hfp, hf, G, h01, hGiff, hGsnc⟩ := id hres
  haveI := hfp
  haveI : IsNormal Y :=
    isNormal_of_isRegular Y (MMP.Threefold.Resolution.isRegular_of_isSmoothScheme hYsm)
  haveI : IsIntegral Y := hYvar.toIsIntegral
  haveI : LocallyOfFiniteType (f ≫ sX) := hYvar.toLocallyOfFiniteType
  haveI : IsLocallyNoetherian Y := LocallyOfFiniteType.isLocallyNoetherian (f ≫ sX)
  have hY : IsNormalVariety k (f ≫ sX) := ⟨hYvar, inferInstance⟩
  refine ⟨⟨hlv.isNormalVariety, hD⟩, hYvar, hYsm, hfp, hf, G, h01, fun P => ?_, hGsnc⟩
  rw [hGiff P]
  by_cases hE : IsExceptionalPrimeDivisor sX f P
  · simp [hE]
  · obtain ⟨Q, hQ⟩ := exists_birationalInverseTransform_apply_eq hX hn f hY hf hE
    simp only [hE, or_false, DivisorWithCoeffs.coeff_apply, hQ]
    exact (hsupp Q).symm

/-- The pull-back `div_Y(f^*ω)` of a rational top form is a canonical divisor of `Y` with
`f_* div_Y(f^*ω) = div_X(ω)`. -/
private theorem isCanonicalDivisor_divisorOfForm_pullback_and_transformDivisor_eq [PerfectField k]
    [CompactSpace X] (hX : IsNormalVariety k sX) {n : ℕ} {ω : RationalPluriForms sX n 1}
    (hω : ω ≠ 0) (hK : (divisorOfForm ω).IsCanonicalDivisor sX n) {Y : Scheme.{u}} (f : Y ⟶ X)
    [IsProper f] [IsIntegral Y] [IsLocallyNoetherian Y] [IsNormal Y] [CompactSpace Y]
    [LocallyOfFiniteType (f ≫ sX)] [IsDominant f] (hY : IsNormalVariety k (f ≫ sX))
    (hf : IsBirationalMorphism f) :
    (divisorOfForm (pullbackRationalPluriForms sX f ω)).IsCanonicalDivisor (f ≫ sX) n ∧
      RationalMap.transformDivisor (X := Y) f.toRationalMap
        (divisorOfForm (pullbackRationalPluriForms sX f ω)) = divisorOfForm ω := by
  have hn := hK.topologicalKrullDim_eq
  have hd := toNat_trdeg_functionField_of_topologicalKrullDim_eq (sX := sX) hn
  have hnY : topologicalKrullDim Y = n := by
    haveI := hX.1
    haveI := hY.1
    exact (MMP.Intersection.topologicalKrullDim_eq_of_isBirationalMorphism sX (f ≫ sX) hf).symm.trans
      hn
  have hσ0 := MMP.Fourfold.SNCWeight.SNCModel.pullbackRationalPluriForms_ne_zero' f
    hf.functionFieldMap_bijective hd hω
  obtain ⟨K₀, hK₀⟩ := MMP.Mori.exists_isCanonicalDivisor_of_isNormalVariety (f ≫ sX) hY hnY
  refine ⟨hK₀.of_linearlyEquivalent (by
    simpa using MMP.Positivity.linearlyEquivalent_divisorOfForm_zsmul hY hK₀ hσ0), ?_⟩
  refine Finsupp.ext fun P => ?_
  obtain ⟨E', hE', hiso, htr⟩ :=
    MMP.Positivity.exists_isIso_stalkMap_forall_transformDivisor_apply hX hY hf P
  rw [htr]
  change E'.ordForm (pullbackRationalPluriForms sX f ω) = P.ordForm ω
  exact MMP.Positivity.ordForm_pullbackRationalPluriForms_of_isIso f hf.functionFieldMap_bijective
    hd E' P hE' ω

/-- The coefficient of `G - K` along `P` for a real divisor `G` and an integral divisor `K`. -/
public theorem coeff_sub_toRDivisor {Y : Scheme.{u}} (G : RDivisor Y) (K : Divisor Y)
    (P : Mori.PrimeDivisor Y) :
    (G - Divisor.toRDivisor K).coeff P = G.coeff P - (K.coeff P : ℝ) := by
  simp only [DivisorWithCoeffs.coeff_apply, Finsupp.sub_apply]
  rfl

/-- **A klt criterion on a fixed log resolution.** Let `f : Y ⟶ X` be a log resolution of `(X, Δ)`
and `D` a boundary with the same components as `Δ`, with `K_X + D` `ℝ`-Cartier, `K_X = div ω`. If
all coefficients of `D` are `< 1`, and the coefficients along the exceptional divisors of
`f^*(K_X + D) - div_Y(f^*ω)` are `< 1`, then `(X, D)` is klt. -/
private theorem isKawamataLogTerminal_of_coeff_lt_one [CharZero k] [CompactSpace X]
    (hX : IsNormalVariety k sX) {n : ℕ} {ω : RationalPluriForms sX n 1} (hω : ω ≠ 0)
    (hK : (divisorOfForm ω).IsCanonicalDivisor sX n) {Δ D : RDivisor X} {Y : Scheme.{u}}
    {f : Y ⟶ X} [IsProper f] [IsIntegral Y] [IsLocallyNoetherian Y] [IsNormal Y] [CompactSpace Y]
    [LocallyOfFiniteType (f ≫ sX)] [IsDominant f] (hres : IsLogResolution sX Δ f)
    (hD : IsBoundary D) (hsupp : ∀ P, D.coeff P ≠ 0 ↔ Δ.coeff P ≠ 0)
    (hcart : IsCartierCombination (Divisor.toRDivisor (divisorOfForm ω) + D))
    (hlt : ∀ P, D.coeff P < 1)
    (hexc : ∀ G : RDivisor Y,
      IsRCartierPullback f (Divisor.toRDivisor (divisorOfForm ω) + D) G →
      ∀ E, IsExceptionalPrimeDivisor sX f E →
        G.coeff E - ((divisorOfForm (pullbackRationalPluriForms sX f ω)).coeff E : ℝ) < 1) :
    IsKawamataLogTerminal sX n (divisorOfForm ω) D := by
  classical
  have hn := hK.topologicalKrullDim_eq
  have hres' := isLogResolution_of_forall_coeff_ne_zero_iff hX hn hres hD hsupp
  obtain ⟨hlv, hYvar, hYsm, hfp, hf, G0, h01, hGiff, hGsnc⟩ := id hres
  have hY : IsNormalVariety k (f ≫ sX) := ⟨hYvar, inferInstance⟩
  obtain ⟨hKY, hpush⟩ :=
    isCanonicalDivisor_divisorOfForm_pullback_and_transformDivisor_eq hX hω hK f hY hf
  obtain ⟨G, hG, -⟩ := existsUnique_isRCartierPullback f hcart
  refine hres'.isKawamataLogTerminal_of_forall_coeff_lt_one hK hcart hKY hpush
    (Γ := G - Divisor.toRDivisor (divisorOfForm (pullbackRationalPluriForms sX f ω)))
    (by rwa [add_sub_cancel]) fun P => ?_
  rw [coeff_sub_toRDivisor]
  by_cases hE : IsExceptionalPrimeDivisor sX f P
  · exact hexc G hG P hE
  · obtain ⟨Q, hQ⟩ := exists_birationalInverseTransform_apply_eq hX hn f hY hf hE
    obtain ⟨Ex, a, G', hEx, hG', -, hform⟩ := discrepancy_formula hX D ω hω hK hcart f hY hf
    have hGG := IsRCartierPullback.eq f hG' hG
    have hPEx : P ∉ Ex := fun h => hE ((hEx P).mp h)
    have h := DFunLike.congr_fun hform P
    simp only [Finsupp.add_apply, Finsupp.coe_finset_sum, Finset.sum_apply,
      Finsupp.single_apply, Finset.sum_ite_eq', hPEx, if_false, add_zero, hGG, hQ] at h
    have h2 : G.coeff P - ((divisorOfForm (pullbackRationalPluriForms sX f ω)).coeff P : ℝ) =
        D Q := by
      rw [DivisorWithCoeffs.coeff_apply]
      change G P - ((divisorOfForm (pullbackRationalPluriForms sX f ω)) P : ℝ) = D Q
      change ((divisorOfForm (pullbackRationalPluriForms sX f ω)) P : ℝ) + D Q = G P at h
      linarith
    rw [h2]
    exact hlt Q

end Geometry

section Convexity

open Filter Topology MMP.Fourfold

/-- The vertices of a box carry positive weights with barycentre any interior point. -/
private theorem exists_pos_weights_corner {m : ℕ} (a b t : Fin m → ℝ)
    (h : ∀ i, a i < t i ∧ t i < b i) :
    ∃ ρ : (Fin m → Bool) → ℝ, (∀ ε, 0 < ρ ε) ∧ ∑ ε, ρ ε = 1 ∧
      ∀ i, ∑ ε, ρ ε * (if ε i then b i else a i) = t i := by
  classical
  let w : Fin m → Bool → ℝ := fun i x =>
    if x then (t i - a i) / (b i - a i) else (b i - t i) / (b i - a i)
  have hw0 : ∀ i x, 0 < w i x := fun i x => by
    have h1 : 0 < b i - a i := by linarith [(h i).1, (h i).2]
    cases x
    · simpa [w] using div_pos (by linarith [(h i).2] : 0 < b i - t i) h1
    · simpa [w] using div_pos (by linarith [(h i).1] : 0 < t i - a i) h1
  have hw1 : ∀ i, w i true + w i false = 1 := fun i => by
    have h1 : b i - a i ≠ 0 := by linarith [(h i).1, (h i).2]
    simp only [w, if_true, Bool.false_eq_true, if_false]
    field_simp
    ring
  refine ⟨fun ε => ∏ i, w i (ε i), fun ε => Finset.prod_pos fun i _ => hw0 i _, ?_, fun i => ?_⟩
  · have := Finset.prod_univ_sum (fun _ : Fin m => (Finset.univ : Finset Bool)) w
    rw [Fintype.piFinset_univ] at this
    simp only [Fintype.sum_bool, hw1, Finset.prod_const_one] at this
    simpa using this.symm
  · let g : Bool → ℝ := fun x => if x then b i else a i
    have := Finset.prod_univ_sum (fun _ : Fin m => (Finset.univ : Finset Bool))
      (fun i' x => w i' x * (if i' = i then g x else 1))
    rw [Fintype.piFinset_univ] at this
    have e1 : ∀ ε : Fin m → Bool, ∏ i', w i' (ε i') * (if i' = i then g (ε i') else 1) =
        (∏ i', w i' (ε i')) * g (ε i) := fun ε => by
      rw [Finset.prod_mul_distrib]
      congr 1
      simp
    simp only [e1] at this
    have e2 : ∏ i', ∑ x : Bool, w i' x * (if i' = i then g x else 1) = t i := by
      rw [Finset.prod_eq_single i]
      · simp only [Fintype.sum_bool, g, w, if_true, Bool.false_eq_true, if_false]
        have h1 : b i - a i ≠ 0 := by linarith [(h i).1, (h i).2]
        field_simp
        ring
      · intro i' _ hi'
        simp [hi', Fintype.sum_bool, hw1]
      · simp
    rw [e2] at this
    simpa [g, mul_comm, Finset.sum_mul] using this.symm

/-- A convex combination of the images of finitely many points under an affine map is the image of
the corresponding convex combination of the points. -/
public theorem sum_mul_add_sum_mul_eq {κ : Type*} [Fintype κ] {m : ℕ} (ρ : κ → ℝ)
    (hρ : ∑ j, ρ j = 1) (a : ℝ) (e : Fin m → ℝ) (x : κ → Fin m → ℝ) (y : Fin m → ℝ)
    (hxy : ∀ i, ∑ j, ρ j * x j i = y i) :
    ∑ j, ρ j * (a + ∑ i, x j i * e i) = a + ∑ i, y i * e i := by
  have h2 : ∀ j, ρ j * (a + ∑ i, x j i * e i) = ρ j * a + ∑ i, (ρ j * x j i) * e i := fun j => by
    rw [mul_add, Finset.mul_sum]
    congr 1
    exact Finset.sum_congr rfl fun _ _ => by ring
  simp only [h2, Finset.sum_add_distrib]
  rw [← Finset.sum_mul, hρ, one_mul, Finset.sum_comm]
  congr 1
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [← Finset.sum_mul, hxy i]

/-- A point `δ` of a rational polyhedron `N` is a convex combination with positive weights of
finitely many rational points of `N` lying in the smallest rational affine subspace through
`δ`. -/
private theorem exists_rat_convexCombination_mem {p : ℕ} {N : Set (Fin p → ℝ)}
    (hN : IsRationalPolyhedron N) {δ : Fin p → ℝ} (hδ : δ ∈ N) :
    ∃ (M : ℕ) (q : Fin M → Fin p → ℚ) (ρ : Fin M → ℝ), (∀ j, 0 < ρ j) ∧ ∑ j, ρ j = 1 ∧
      (∀ i, ∑ j, ρ j * (q j i : ℝ) = δ i) ∧
      ∀ j, (fun i => (q j i : ℝ)) ∈ N ∧ (fun i => (q j i : ℝ)) ∈ rationalAffineHull δ := by
  classical
  obtain ⟨m, p₀, e, hind, hpW, hchar⟩ := exists_rational_frame δ
  have hNn := mem_nhdsWithin_rationalAffineHull hN hδ
  obtain ⟨t, ht⟩ := (hchar δ).1 (self_mem_rationalAffineHull δ)
  let φ : (Fin m → ℝ) → (Fin p → ℝ) := fun s j => (p₀ j : ℝ) + ∑ i, s i * (e i j : ℝ)
  have hφW : ∀ s, φ s ∈ rationalAffineHull δ := fun s => (hchar _).2 ⟨s, rfl⟩
  have hφc : Continuous φ := by
    refine continuous_pi fun j => ?_
    simp only [φ]
    fun_prop
  have ht' : φ t = δ := ht.symm
  have hpre : φ ⁻¹' N ∈ 𝓝 t :=
    tendsto_nhdsWithin_iff.2 ⟨ht' ▸ hφc.tendsto t, Eventually.of_forall hφW⟩ hNn
  obtain ⟨a, b, hab, hsub⟩ := exists_rat_box_subset hpre
  obtain ⟨ρ, hρ0, hρ1, hρv⟩ :=
    exists_pos_weights_corner (fun i => (a i : ℝ)) (fun i => (b i : ℝ)) t hab
  let v : (Fin m → Bool) → Fin m → ℚ := fun ε i => if ε i then b i else a i
  have hvR : ∀ ε i, ((v ε i : ℚ) : ℝ) = if ε i then (b i : ℝ) else (a i : ℝ) := fun ε i => by
    simp only [v]
    split_ifs <;> rfl
  let qq : (Fin m → Bool) → Fin p → ℚ := fun ε j => p₀ j + ∑ i, v ε i * e i j
  have hqq : ∀ ε, (fun j => ((qq ε j : ℚ) : ℝ)) = φ (fun i => ((v ε i : ℚ) : ℝ)) := fun ε => by
    funext j
    simp [qq, φ]
  let eq := Fintype.equivFin (Fin m → Bool)
  refine ⟨Fintype.card (Fin m → Bool), fun j => qq (eq.symm j), fun j => ρ (eq.symm j),
    fun j => hρ0 _, ?_, ?_, fun j => ?_⟩
  · exact (Equiv.sum_comp eq.symm ρ).trans hρ1
  · intro i
    rw [Equiv.sum_comp eq.symm (fun ε => ρ ε * ((qq ε i : ℚ) : ℝ))]
    have h1 : ∀ ε, ((qq ε i : ℚ) : ℝ) = (p₀ i : ℝ) + ∑ i', ((v ε i' : ℚ) : ℝ) * (e i' i : ℝ) := by
      intro ε
      simp [qq]
    have hδi : δ i = (p₀ i : ℝ) + ∑ i', t i' * (e i' i : ℝ) := congrFun ht i
    simp only [h1]
    rw [hδi]
    exact sum_mul_add_sum_mul_eq ρ hρ1 (p₀ i : ℝ) (fun i' => (e i' i : ℝ))
      (fun ε i' => ((v ε i' : ℚ) : ℝ)) t fun i' => by simp_rw [hvR]; exact hρv i'
  · rw [hqq]
    refine ⟨hsub _ fun i => ?_, hφW _⟩
    rw [hvR]
    have := hab i
    split_ifs
    · exact ⟨by linarith [this.1, this.2], le_rfl⟩
    · exact ⟨le_rfl, by linarith [this.1, this.2]⟩

/-- A finite family of rational affine inequalities cuts out a rational polyhedron. -/
private theorem isRationalPolyhedron_of_forall {p : ℕ} {κ : Type*} [Finite κ]
    (F : κ → (Fin p → ℚ) × ℚ) (S : Set (Fin p → ℝ))
    (hS : ∀ x, x ∈ S ↔ ∀ k, 0 ≤ ratAffineForm (F k) x) : IsRationalPolyhedron S := by
  classical
  haveI := Fintype.ofFinite κ
  refine ⟨∅, Finset.univ.image F, Set.ext fun x => ?_⟩
  simp only [hS, Finset.notMem_empty, false_imp_iff, implies_true, true_and, Set.mem_setOf_eq,
    Finset.mem_image, Finset.mem_univ, true_and, forall_exists_index, forall_apply_eq_imp_iff]

/-- Finitely many positive reals have a common rational positive lower bound. -/
private theorem exists_rat_lt_of_forall_pos {κ : Type*} [Finite κ] (f : κ → ℝ)
    (h : ∀ x, 0 < f x) : ∃ ε : ℚ, 0 < ε ∧ ∀ x, (ε : ℝ) < f x := by
  rcases isEmpty_or_nonempty κ with hκ | hκ
  · exact ⟨1, one_pos, fun x => (IsEmpty.false x).elim⟩
  · haveI := Fintype.ofFinite κ
    obtain ⟨x₀, -, hx₀⟩ := Finset.exists_min_image Finset.univ f Finset.univ_nonempty
    obtain ⟨ε, hε0, hε⟩ := exists_rat_btwn (h x₀)
    exact ⟨ε, by exact_mod_cast hε0, fun x => hε.trans_le (hx₀ x (Finset.mem_univ x))⟩

/-- Swapping the two sums in `∑ⱼ (∑ᵢ aᵢ wⱼᵢ) tⱼ`. -/
public theorem sum_mul_sum_mul_comm {ι : Type*} [Fintype ι] {p : ℕ} (a : ι → ℝ)
    (w : Fin p → ι → ℝ) (t : Fin p → ℝ) :
    ∑ j, (∑ i, a i * w j i) * t j = ∑ i, a i * ∑ j, t j * w j i := by
  simp only [Finset.sum_mul, Finset.mul_sum]
  rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => by ring

/-- A rational affine relation satisfied by the coefficients `b₀ + ∑ⱼ tbⱼ wⱼ` holds for the
coefficients `b₀ + ∑ⱼ tⱼ wⱼ` at every `t` in the smallest rational affine subspace through `tb`. -/
public theorem sum_mul_affine_eq_of_mem_rationalAffineHull {ι : Type*} [Fintype ι] {p : ℕ}
    (b₀ : ι → ℚ) (w : Fin p → ι → ℚ) (l : ι → ℚ) (μ : ℚ) {tb t : Fin p → ℝ}
    (ht : t ∈ rationalAffineHull tb)
    (hl : ∑ i, (l i : ℝ) * ((b₀ i : ℝ) + ∑ j, tb j * (w j i : ℝ)) = μ) :
    ∑ i, (l i : ℝ) * ((b₀ i : ℝ) + ∑ j, t j * (w j i : ℝ)) = μ := by
  let Rl : (Fin p → ℚ) × ℚ := (fun j => ∑ i, l i * w j i, ∑ i, l i * b₀ i - μ)
  have hRl : ∀ s : Fin p → ℝ, ratAffineForm Rl s =
      ∑ i, (l i : ℝ) * ((b₀ i : ℝ) + ∑ j, s j * (w j i : ℝ)) - μ := by
    intro s
    simp only [ratAffineForm, Rl]
    push_cast
    have key : ∑ j, (∑ i, (l i : ℝ) * (w j i : ℝ)) * s j =
        ∑ i, (l i : ℝ) * ∑ j, s j * (w j i : ℝ) :=
      sum_mul_sum_mul_comm (fun i => (l i : ℝ)) (fun j i => (w j i : ℝ)) s
    simp only [mul_add, Finset.sum_add_distrib, key]
    ring
  have h1 := (mem_rationalAffineHull.mp ht) Rl (by rw [hRl, hl, sub_self])
  rw [hRl] at h1
  linarith

end Convexity

section Coefficients

variable {X : Scheme.{u}}

open scoped Classical in
/-- The coefficients of `∑_{P ∈ s} f(P) P` for a finite set `s` of prime divisors. -/
private theorem coeff_sum_single_coe {R : Type*} [AddCommMonoid R]
    (s : Finset (Mori.PrimeDivisor X)) (f : s → R) (Γ : Mori.PrimeDivisor X) :
    (∑ i : s, Finsupp.single i.1 (f i) : DivisorWithCoeffs R X).coeff Γ =
      if h : Γ ∈ s then f ⟨Γ, h⟩ else 0 := by
  classical
  rw [DivisorWithCoeffs.coeff_apply, Finsupp.finset_sum_apply]
  split_ifs with h
  · rw [Finset.sum_eq_single ⟨Γ, h⟩ (fun i _ hi => by
      simp only [Finsupp.single_apply]
      exact if_neg fun h' => hi (Subtype.ext h')) (by simp)]
    simp
  · exact Finset.sum_eq_zero fun i _ => by
      simp only [Finsupp.single_apply]
      exact if_neg fun (h' : i.1 = Γ) => h (h' ▸ i.2)

open scoped Classical in
/-- Casting the coefficients of `∑_{P ∈ s} f(P) P` from `ℚ` to `ℝ`. -/
private theorem toRDivisor_sum_single_coe (s : Finset (Mori.PrimeDivisor X)) (f : s → ℚ) :
    QDivisor.toRDivisor (∑ i : s, Finsupp.single i.1 (f i)) =
      ∑ i : s, Finsupp.single i.1 ((f i : ℚ) : ℝ) := by
  refine DivisorWithCoeffs.ext' fun Γ => ?_
  rw [QDivisor.coeff_toRDivisor, coeff_sum_single_coe, coeff_sum_single_coe]
  split_ifs <;> simp

end Coefficients

variable {k : Type u} [Field k] [CharZero k] {X : Scheme.{u}} (sX : X ⟶ Spec (.of k))
  [IsIntegral X] [IsLocallyNoetherian X] [IsNormal X] [CompactSpace X] [LocallyOfFiniteType sX]

/-- A klt pair `(X, Δ)` with `Δ` an `ℝ`-divisor, and an effective `ℚ`-divisor `G ≤ Δ`: then `Δ`
is a convex combination `∑ⱼ rⱼ Δⱼ`, with all `rⱼ > 0`, of effective `ℚ`-divisors `Δⱼ` such that
`G ≤ Δⱼ`, every component of `Δⱼ` is a component of `Δ`, every rational affine relation among
the coefficients of `Δ` holds for those of `Δⱼ`, `K + Δⱼ` is `ℚ`-Cartier and `(X, Δⱼ)` is klt. -/
@[mmp "lem_bfd_real_klt_rational_simplex"]
public theorem IsKawamataLogTerminal.exists_rat_klt_convexCombination {n : ℕ} {K : Divisor X}
    {Δ : RDivisor X} (hΔ : IsKawamataLogTerminal sX n K Δ) {G : QDivisor X}
    (hG : G.IsEffective) (hGΔ : QDivisor.toRDivisor G ≤ Δ) :
    ∃ (N : ℕ) (Δ' : Fin N → QDivisor X) (r : Fin N → ℝ),
      (∀ j, 0 < r j) ∧ ∑ j, r j = 1 ∧ Δ = ∑ j, r j • QDivisor.toRDivisor (Δ' j) ∧
      ∀ j, (Δ' j).IsEffective ∧ G ≤ Δ' j ∧ (Δ' j).support ⊆ Δ.support ∧
        (∀ (l : Mori.PrimeDivisor X → ℚ) (μ : ℚ),
          ∑ P ∈ Δ.support, (l P : ℝ) * Δ.coeff P = μ →
            ∑ P ∈ Δ.support, (l P : ℝ) * ((Δ' j).coeff P : ℝ) = μ) ∧
        (Divisor.toQDivisor K + Δ' j).IsQCartier ∧
        IsKawamataLogTerminal sX n K (QDivisor.toRDivisor (Δ' j)) := by
  classical
  obtain ⟨hlog, hK, hKΔ, hall⟩ := id hΔ
  have hX : IsNormalVariety k sX := hlog.isNormalVariety
  have hbd : IsBoundary Δ := hlog.isBoundary
  obtain ⟨ω, hω0, hωK⟩ := MMP.Positivity.IsCanonicalDivisor.exists_ordForm_eq hX hK
  have hKω : K = divisorOfForm ω := Finsupp.ext fun P => (hωK P).symm
  subst hKω
  let b : Δ.support → ℝ := fun i => Δ.coeff i.1
  have hbsum : ∑ i : Δ.support, Finsupp.single i.1 (b i) = Δ := by
    rw [Finset.sum_coe_sort Δ.support (fun x => Finsupp.single x (Δ.coeff x))]
    exact Finsupp.sum_single Δ
  obtain ⟨Vs, b₀, p, w, hVs, hbV, hVR, -, hpull⟩ :=
    MMP.Fourfold.exists_rat_affineSubspace_isCartierCombination_and_coeff_pullback_affine sX hX hK
      (Subtype.val : Δ.support → Mori.PrimeDivisor X) b (by rw [hbsum]; exact hKΔ)
  let c : (Fin p → ℝ) → Δ.support → ℝ := fun t i => (b₀ i : ℝ) + ∑ j, t j * (w j i : ℝ)
  let cq : (Fin p → ℚ) → Δ.support → ℚ := fun q i => b₀ i + ∑ j, q j * w j i
  have hccast : ∀ q i, ((cq q i : ℚ) : ℝ) = c (fun j => (q j : ℝ)) i := fun q i => by
    simp [cq, c]
  have hcV : ∀ t, c t ∈ Vs := by
    intro t
    rw [hVs, AffineSubspace.mem_mk', Submodule.mem_span_range_iff_exists_fun]
    refine ⟨t, funext fun i => ?_⟩
    simp [c, Finset.sum_apply]
  obtain ⟨tb, htb⟩ : ∃ tb : Fin p → ℝ, ∀ i, c tb i = b i := by
    rw [hVs, AffineSubspace.mem_mk', Submodule.mem_span_range_iff_exists_fun] at hbV
    obtain ⟨t, ht⟩ := hbV
    refine ⟨t, fun i => ?_⟩
    have := congrFun ht i
    simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, vsub_eq_sub, Pi.sub_apply] at this
    simp only [c]
    linarith
  obtain ⟨Y, f, hres, hproj⟩ := exists_isLogResolution_isProjectiveMorphism sX hX Δ hbd
  obtain ⟨hlv, hYvar, hYsm, hfp, hf, G0, h01, hGiff, hGsnc⟩ := id hres
  haveI := hfp
  haveI : IsNormal Y :=
    isNormal_of_isRegular Y (MMP.Threefold.Resolution.isRegular_of_isSmoothScheme hYsm)
  haveI : IsIntegral Y := hYvar.toIsIntegral
  haveI : LocallyOfFiniteType (f ≫ sX) := hYvar.toLocallyOfFiniteType
  haveI : IsLocallyNoetherian Y := LocallyOfFiniteType.isLocallyNoetherian (f ≫ sX)
  haveI : CompactSpace Y := hYvar.toQuasiCompact.compactSpace_of_compactSpace
  haveI : IsDominant f := hf.isDominant
  have hY : IsNormalVariety k (f ≫ sX) := ⟨hYvar, inferInstance⟩
  obtain ⟨α, β, hαβ⟩ := hpull Y f (IsProjectiveMorphism.isProjective hproj) hf
  obtain ⟨hKY, hpush⟩ :=
    isCanonicalDivisor_divisorOfForm_pullback_and_transformDivisor_eq hX hω0 hK f hY hf
  obtain ⟨Ex, a, G₁, hEx, -, -, -⟩ := discrepancy_formula hX Δ ω hω0 hK hKΔ f hY hf
  let kY : Mori.PrimeDivisor Y → ℝ := fun E =>
    ((divisorOfForm (pullbackRationalPluriForms sX f ω)).coeff E : ℝ)
  let γ : Mori.PrimeDivisor Y → (Δ.support → ℝ) → ℝ := fun E x =>
    (α E : ℝ) - kY E + ∑ i, (β E i : ℝ) * x i
  have hγ : ∀ x ∈ Vs, ∀ G' : RDivisor Y,
      IsRCartierPullback f (Divisor.toRDivisor (divisorOfForm ω) +
        ∑ i : Δ.support, Finsupp.single i.1 (x i)) G' → ∀ E, G'.coeff E - kY E = γ E x := by
    intro x hx G' hG' E
    rw [hαβ x hx G' hG' E]
    simp only [γ]
    ring
  have hγb : ∀ E : Mori.PrimeDivisor Y, γ E b < 1 := by
    intro E
    obtain ⟨Gb, hGb, -⟩ := existsUnique_isRCartierPullback f hKΔ
    have hlt := hΔ.coeff_lt_one_of_isRCartierPullback f hY hf hKY hpush
      (Γ := Gb - Divisor.toRDivisor (divisorOfForm (pullbackRationalPluriForms sX f ω)))
      (by rwa [add_sub_cancel]) E
    rw [coeff_sub_toRDivisor] at hlt
    rw [← hγ b hbV Gb (by rw [hbsum]; exact hGb) E]
    exact hlt
  have hb0 : ∀ i, 0 < b i := fun i =>
    lt_of_le_of_ne (hbd i.1).1 (Ne.symm (Finsupp.mem_support_iff.mp i.2))
  have hb1 : ∀ i, b i < 1 := by
    intro i
    have hd := isDiscrepancy_divisorialValuation hX ω hω0 hK hKΔ i.1
    have := hall _ hd.2.2.1 _ ⟨_, hd, rfl⟩
    have e : b i = Δ.coeff i.1 := rfl
    linarith
  obtain ⟨τ, hτ0, hτ⟩ := exists_rat_lt_of_forall_pos
    (Sum.elim (fun i : Δ.support => 1 - b i) (fun E : Ex => 1 - γ E.1 b)) (by
      rintro (i | E)
      · simp only [Sum.elim_inl]; linarith [hb1 i]
      · simp only [Sum.elim_inr]; linarith [hγb E.1])
  have hτ1 : ∀ i, (τ : ℝ) < 1 - b i := fun i => hτ (Sum.inl i)
  have hτ2 : ∀ E : Ex, (τ : ℝ) < 1 - γ E.1 b := fun E => hτ (Sum.inr E)
  obtain ⟨τ', hτ'0, hτ'⟩ := exists_rat_lt_of_forall_pos b hb0
  let g : Δ.support → ℚ := fun i => G.coeff i.1
  have hgb : ∀ i, (g i : ℝ) ≤ b i := fun i => (Finsupp.le_def.mp hGΔ) i.1
  let Nb : Set (Fin p → ℝ) := {t | (∀ i, (g i : ℝ) ≤ c t i ∧ (τ' : ℝ) ≤ c t i ∧ c t i ≤ 1 - τ) ∧
    ∀ E : Ex, γ E.1 (c t) ≤ 1 - τ}
  let F : (Δ.support ⊕ Δ.support ⊕ Δ.support) ⊕ Ex → (Fin p → ℚ) × ℚ := fun x =>
    match x with
    | .inl (.inl i) => (fun j => w j i, b₀ i - g i)
    | .inl (.inr (.inl i)) => (fun j => w j i, b₀ i - τ')
    | .inl (.inr (.inr i)) => (fun j => - w j i, 1 - τ - b₀ i)
    | .inr E => (fun j => - ∑ i, β E.1 i * w j i,
        1 - τ - (α E.1 - ((divisorOfForm (pullbackRationalPluriForms sX f ω)).coeff E.1 : ℚ) +
          ∑ i, β E.1 i * b₀ i))
  have hv1 : ∀ i t, ∑ j, (w j i : ℝ) * t j + (b₀ i : ℝ) = c t i := fun i t => by
    simp only [c]
    rw [add_comm]
    congr 1
    exact Finset.sum_congr rfl fun j _ => mul_comm _ _
  have hv2 : ∀ (E : Mori.PrimeDivisor Y) t,
      ∑ j, ((-∑ i, β E i * w j i : ℚ) : ℝ) * t j +
        ((1 - τ - (α E - ((divisorOfForm (pullbackRationalPluriForms sX f ω)).coeff E : ℚ) +
          ∑ i, β E i * b₀ i) : ℚ) : ℝ) = 1 - τ - γ E (c t) := by
    intro E t
    have key : ∑ j, (∑ i, (β E i : ℝ) * (w j i : ℝ)) * t j =
        ∑ i, (β E i : ℝ) * ∑ j, t j * (w j i : ℝ) :=
      sum_mul_sum_mul_comm (fun i => (β E i : ℝ)) (fun j i => (w j i : ℝ)) t
    simp only [γ, c, kY]
    push_cast
    simp only [neg_mul, Finset.sum_neg_distrib, mul_add, Finset.sum_add_distrib, key]
    ring
  have hNb : ∀ t, t ∈ Nb ↔ ∀ x, 0 ≤ MMP.Fourfold.ratAffineForm (F x) t := by
    intro t
    have e1 : ∀ i, MMP.Fourfold.ratAffineForm (F (.inl (.inl i))) t = c t i - (g i : ℝ) := by
      intro i
      simp only [F, MMP.Fourfold.ratAffineForm]
      push_cast
      linarith [hv1 i t]
    have e2 : ∀ i, MMP.Fourfold.ratAffineForm (F (.inl (.inr (.inl i)))) t = c t i - (τ' : ℝ) := by
      intro i
      simp only [F, MMP.Fourfold.ratAffineForm]
      push_cast
      linarith [hv1 i t]
    have e3 : ∀ i, MMP.Fourfold.ratAffineForm (F (.inl (.inr (.inr i)))) t =
        1 - (τ : ℝ) - c t i := by
      intro i
      simp only [F, MMP.Fourfold.ratAffineForm]
      push_cast
      simp only [neg_mul, Finset.sum_neg_distrib]
      linarith [hv1 i t]
    have e4 : ∀ E : Ex, MMP.Fourfold.ratAffineForm (F (.inr E)) t =
        1 - (τ : ℝ) - γ E.1 (c t) := by
      intro E
      simp only [F, MMP.Fourfold.ratAffineForm]
      linarith [hv2 E.1 t]
    constructor
    · rintro ⟨h1, h2⟩ (((i | (i | i))) | E)
      · linarith [e1 i, (h1 i).1]
      · linarith [e2 i, (h1 i).2.1]
      · linarith [e3 i, (h1 i).2.2]
      · linarith [e4 E, h2 E]
    · intro h
      refine ⟨fun i => ⟨?_, ?_, ?_⟩, fun E => ?_⟩
      · linarith [e1 i, h (.inl (.inl i))]
      · linarith [e2 i, h (.inl (.inr (.inl i)))]
      · linarith [e3 i, h (.inl (.inr (.inr i)))]
      · linarith [e4 E, h (.inr E)]
  have hNpoly : MMP.Fourfold.IsRationalPolyhedron Nb := isRationalPolyhedron_of_forall F Nb hNb
  have hctb : c tb = b := funext htb
  have htbN : tb ∈ Nb := by
    refine ⟨fun i => ⟨?_, ?_, ?_⟩, fun E => ?_⟩
    · rw [htb]; exact hgb i
    · rw [htb]; exact (hτ' i).le
    · rw [htb]; linarith [hτ1 i]
    · rw [hctb]; linarith [hτ2 E]
  obtain ⟨M, q, ρ, hρ0, hρ1, hρtb, hq⟩ := exists_rat_convexCombination_mem hNpoly htbN
  have hcomb : ∀ i, ∑ j, ρ j * c (fun i' => (q j i' : ℝ)) i = b i := fun i =>
    (sum_mul_add_sum_mul_eq ρ hρ1 (b₀ i : ℝ) (fun j => (w j i : ℝ))
      (fun j i' => (q j i' : ℝ)) tb hρtb).trans (htb i)
  refine ⟨M, fun j => ∑ i : Δ.support, Finsupp.single i.1 (cq (q j) i), ρ, hρ0, hρ1, ?_,
    fun j => ?_⟩
  · refine DivisorWithCoeffs.ext' fun Γ => ?_
    have h1 : ∀ j, (ρ j • QDivisor.toRDivisor
        (∑ i : Δ.support, Finsupp.single i.1 (cq (q j) i))).coeff Γ =
        ρ j * (if h : Γ ∈ Δ.support then c (fun i' => (q j i' : ℝ)) ⟨Γ, h⟩ else 0) := by
      intro j
      rw [DivisorWithCoeffs.coeff_smul, toRDivisor_sum_single_coe, coeff_sum_single_coe]
      split_ifs with h
      · rw [smul_eq_mul, hccast]
      · simp
    have hsum : (∑ j, ρ j • QDivisor.toRDivisor
        (∑ i : Δ.support, Finsupp.single i.1 (cq (q j) i))).coeff Γ =
        ∑ j, (ρ j • QDivisor.toRDivisor
          (∑ i : Δ.support, Finsupp.single i.1 (cq (q j) i))).coeff Γ := by
      simp only [DivisorWithCoeffs.coeff_apply, Finsupp.finset_sum_apply]
    rw [hsum]
    by_cases h : Γ ∈ Δ.support
    · simp only [h1, dif_pos h]
      rw [hcomb ⟨Γ, h⟩]
    · simp only [h1, dif_neg h, mul_zero, Finset.sum_const_zero]
      exact Finsupp.notMem_support_iff.mp h
  · beta_reduce
    obtain ⟨hqN, hqW⟩ := hq j
    obtain ⟨hN1, hN2⟩ := hqN
    generalize hD' : (∑ i : Δ.support, Finsupp.single i.1 (cq (q j) i) : QDivisor X) = D'
    have hcR : ∀ i, ((cq (q j) i : ℚ) : ℝ) = c (fun i' => (q j i' : ℝ)) i := hccast (q j)
    have hD'c : ∀ Γ, D'.coeff Γ = if h : Γ ∈ Δ.support then cq (q j) ⟨Γ, h⟩ else 0 := by
      intro Γ
      rw [← hD']
      exact coeff_sum_single_coe _ _ _
    have hDR : QDivisor.toRDivisor D' =
        ∑ i : Δ.support, Finsupp.single i.1 (c (fun i' => (q j i' : ℝ)) i) := by
      rw [← hD', toRDivisor_sum_single_coe]
      exact Finset.sum_congr rfl fun i _ => by rw [hcR]
    have hDRc : ∀ Γ, (QDivisor.toRDivisor D').coeff Γ =
        if h : Γ ∈ Δ.support then c (fun i' => (q j i' : ℝ)) ⟨Γ, h⟩ else 0 := by
      intro Γ
      rw [QDivisor.coeff_toRDivisor, hD'c]
      split_ifs with h
      · exact hcR _
      · simp
    have hτ'R : (0 : ℝ) < τ' := by exact_mod_cast hτ'0
    have hτR : (0 : ℝ) < τ := by exact_mod_cast hτ0
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
    · intro Γ
      rw [hD'c]
      split_ifs with h
      · have : (0 : ℝ) < cq (q j) ⟨Γ, h⟩ := by
          rw [hcR]; linarith [(hN1 ⟨Γ, h⟩).2.1]
        exact_mod_cast this.le
      · exact le_rfl
    · refine Finsupp.le_def.mpr fun Γ => ?_
      have hΓ := hD'c Γ
      rw [DivisorWithCoeffs.coeff_apply] at hΓ
      rw [hΓ]
      split_ifs with h
      · have : ((g ⟨Γ, h⟩ : ℚ) : ℝ) ≤ cq (q j) ⟨Γ, h⟩ := by
          rw [hcR]; exact (hN1 ⟨Γ, h⟩).1
        exact_mod_cast this
      · have h0 : Δ Γ = 0 := Finsupp.notMem_support_iff.mp h
        have h3 : ((G Γ : ℚ) : ℝ) ≤ Δ Γ := (Finsupp.le_def.mp hGΔ) Γ
        rw [h0] at h3
        exact_mod_cast h3
    · intro Γ hΓ
      by_contra h
      have : D' Γ = 0 := by
        rw [← DivisorWithCoeffs.coeff_apply, hD'c, dif_neg h]
      exact (Finsupp.mem_support_iff.mp hΓ) this
    · intro l μ hl
      have h0 : ∑ i : Δ.support, (l i.1 : ℝ) * c tb i = μ := by
        rw [hctb]
        exact (Finset.sum_coe_sort Δ.support (fun P => (l P : ℝ) * Δ.coeff P)).trans hl
      have h1 := MMP.Flips.sum_mul_affine_eq_of_mem_rationalAffineHull b₀ w
        (fun i : Δ.support => l i.1) μ hqW h0
      have hcoe : ∀ i : Δ.support, ((D'.coeff i.1 : ℚ) : ℝ) = c (fun i' => (q j i' : ℝ)) i := by
        intro i
        rw [hD'c, dif_pos i.2]
        exact hcR i
      rw [← Finset.sum_coe_sort Δ.support (fun P => (l P : ℝ) * ((D'.coeff P : ℚ) : ℝ))]
      simp only [hcoe]
      exact h1
    · refine MMP.Flips.QDivisor.isQCartier_of_isCartierCombination ?_
      rw [map_add, QDivisor.toRDivisor_toQDivisor, hDR]
      exact hVR _ (hcV _)
    · refine isKawamataLogTerminal_of_coeff_lt_one hX hω0 hK hres (D := QDivisor.toRDivisor D')
        ?_ ?_ ?_ ?_ ?_
      · intro Γ
        rw [hDRc]
        split_ifs with h
        · exact ⟨by linarith [(hN1 ⟨Γ, h⟩).2.1], by linarith [(hN1 ⟨Γ, h⟩).2.2]⟩
        · exact ⟨le_rfl, zero_le_one⟩
      · intro Γ
        rw [hDRc]
        by_cases h : Γ ∈ Δ.support
        · rw [dif_pos h]
          exact ⟨fun _ => Finsupp.mem_support_iff.mp h,
            fun _ => (by linarith [(hN1 ⟨Γ, h⟩).2.1] : (0 : ℝ) < _).ne'⟩
        · rw [dif_neg h]
          exact ⟨fun h' => absurd rfl h', fun h' => absurd (Finsupp.notMem_support_iff.mp h) h'⟩
      · rw [hDR]
        exact hVR _ (hcV _)
      · intro Γ
        rw [hDRc]
        split_ifs with h
        · linarith [(hN1 ⟨Γ, h⟩).2.2]
        · exact zero_lt_one
      · intro G' hG' E hE
        have h1 := hγ (c fun i' => (q j i' : ℝ)) (hcV _) G' (by rwa [hDR] at hG') E
        have h2 := hN2 ⟨E, (hEx E).2 hE⟩
        change G'.coeff E - kY E < 1
        rw [h1]
        linarith

end MMP.Flips
