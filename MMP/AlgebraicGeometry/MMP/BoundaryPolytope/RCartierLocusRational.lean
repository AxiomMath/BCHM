module
public import MMP.AlgebraicGeometry.MMP.BoundaryPolytope.RationalAffineSubspace
public import MMP.Analysis.Convex.Polyhedron.RationalAffineIntersection
public import MMP.AlgebraicGeometry.Divisor.SmallAffineMovingDivisors
public import MMP.AlgebraicGeometry.Singularities.BoundaryPerturbation

/-!
# The $\mathbb{R}$-Cartier locus of an adjoint family is rational

Let $X$ be a normal variety with canonical divisor $K_X$, and let $V$ be a rational affine subspace
of the real vector space of $\mathbb{R}$-divisors on $X$, that is, a finite-dimensional affine
subspace spanned by $\mathbb{Q}$-divisors. The adjoint family over $V$ is the family of divisors
$K_X + B$ for $B \in V$, and its $\mathbb{R}$-Cartier locus is the set $C$ of $B \in V$ such that
$K_X + B$ is $\mathbb{R}$-Cartier. Since an affine combination of $\mathbb{R}$-Cartier divisors is
$\mathbb{R}$-Cartier, $C$ is an affine subspace of $V$. The main result is that $C$ is either empty
or a rational affine subspace.

## Main results

* `Mori.RDivisor.IsRationalAffineSubspace.eq_empty_or_isRationalAffineSubspace_sep`: the set
  of $B \in V$ with $K_X + B$ $\mathbb{R}$-Cartier is empty or a rational affine subspace.

## Implementation notes

The divisors supported on the finitely many prime divisors occurring in $V$ are identified with
$\mathbb{R}^S$, for $S$ a finite set of prime divisors. A nonempty affine subspace $A$ of
$\mathbb{R}^S$ that contains, around each of its points, a rational affine subspace is a rational
affine subspace, since $A$ is the affine span of finitely many rational points. The image of $C$
in $\mathbb{R}^S$ is such a subspace, so $C$ is a rational affine subspace.

## References

* [C. Birkar, P. Cascini, C. Hacon, J. McKernan, *Existence of minimal models for varieties of
  log general type*][BCHM], §3.7
-/

open CategoryTheory AlgebraicGeometry MMP.Flips

universe u

namespace MMP.BCHM

section Euclid

variable {ι : Type*}

private lemma range_param_eq_mk' {κ : Type*} [Fintype κ] {M : Type*} [AddCommGroup M]
    [Module ℝ M] (a : M) (v : κ → M) :
    (Set.range fun t : κ → ℝ => a + ∑ i, t i • v i) =
      (AffineSubspace.mk' a (Submodule.span ℝ (Set.range v)) : Set M) := by
  ext x
  simp only [Set.mem_range, SetLike.mem_coe, AffineSubspace.mem_mk', vsub_eq_sub,
    Submodule.mem_span_range_iff_exists_fun]
  constructor
  · rintro ⟨t, rfl⟩
    exact ⟨t, by simp⟩
  · rintro ⟨c, hc⟩
    exact ⟨c, by rw [hc]; simp⟩

private lemma closed_of_isRat {V : Set (ι → ℝ)} (hV : IsRationalAffineSubspace V) {x y z : ι → ℝ}
    (hx : x ∈ V) (hy : y ∈ V) (hz : z ∈ V) (r : ℝ) : r • (x - y) + z ∈ V := by
  obtain ⟨p, d₀, d, rfl⟩ := hV
  rw [range_param_eq_mk'] at hx hy hz ⊢
  exact AffineSubspace.smul_vsub_vadd_mem _ r hx hy hz

private lemma isRat_affineSpan_finset (F : Finset (ι → ℚ)) (hF : F.Nonempty) :
    IsRationalAffineSubspace
      ((affineSpan ℝ ((fun q : ι → ℚ => fun j => (q j : ℝ)) '' (F : Set (ι → ℚ))) :
        AffineSubspace ℝ (ι → ℝ)) : Set (ι → ℝ)) := by
  classical
  obtain ⟨q₀, hq₀⟩ := hF
  set cast : (ι → ℚ) → (ι → ℝ) := fun q j => (q j : ℝ) with hcast
  set s := cast '' (F : Set (ι → ℚ)) with hs
  have h0 : cast q₀ ∈ s := ⟨q₀, hq₀, rfl⟩
  let e : Fin F.card ≃ F := F.equivFin.symm
  refine ⟨F.card, q₀, fun i => (e i).1 - q₀, ?_⟩
  have hrange : Set.range (fun i : Fin F.card => fun j => (((e i).1 - q₀) j : ℝ)) =
      (fun x => x -ᵥ cast q₀) '' s := by
    ext x
    simp only [Set.mem_range, Set.mem_image, hs, vsub_eq_sub]
    constructor
    · rintro ⟨i, rfl⟩
      exact ⟨cast (e i).1, ⟨(e i).1, (e i).2, rfl⟩, by ext j; simp [hcast]⟩
    · rintro ⟨y, ⟨f, hf, rfl⟩, rfl⟩
      refine ⟨e.symm ⟨f, hf⟩, ?_⟩
      ext j
      simp [hcast]
  have hdir : (Submodule.span ℝ
      (Set.range (fun i : Fin F.card => fun j => (((e i).1 - q₀) j : ℝ)))) =
      (affineSpan ℝ s).direction := by
    rw [hrange, direction_affineSpan, vectorSpan_eq_span_vsub_set_right ℝ h0]
  refine Eq.trans ?_ (range_param_eq_mk' (cast q₀)
    (fun i : Fin F.card => fun j => (((e i).1 - q₀) j : ℝ))).symm
  rw [hdir, AffineSubspace.mk'_eq (subset_affineSpan ℝ s h0)]

private lemma subset_affineSpan_rat {W : Set (ι → ℝ)} (hW : IsRationalAffineSubspace W) :
    W ⊆ (affineSpan ℝ {x | x ∈ W ∧ ∃ q : ι → ℚ, x = fun j => (q j : ℝ)} :
      AffineSubspace ℝ (ι → ℝ)) := by
  classical
  obtain ⟨p, d₀, d, rfl⟩ := hW
  rintro _ ⟨t, rfl⟩
  set s : Set (ι → ℝ) := {x | x ∈ Set.range (fun t : Fin p → ℝ =>
    (fun j => (d₀ j : ℝ)) + ∑ i, t i • fun j => (d i j : ℝ)) ∧
      ∃ q : ι → ℚ, x = fun j => (q j : ℝ)} with hs
  have h0 : (fun j => (d₀ j : ℝ)) ∈ s :=
    ⟨⟨0, by simp⟩, d₀, rfl⟩
  have hi : ∀ i, (fun j => ((d₀ + d i) j : ℝ)) ∈ s := by
    intro i
    refine ⟨⟨Pi.single i 1, ?_⟩, d₀ + d i, rfl⟩
    ext j
    simp [Pi.single_apply]
  have hv : ∑ i, t i • (fun j => (d i j : ℝ)) ∈
      (affineSpan ℝ s).direction := by
    refine Submodule.sum_mem _ fun i _ => Submodule.smul_mem _ _ ?_
    have := AffineSubspace.vsub_mem_direction (subset_affineSpan ℝ s (hi i))
      (subset_affineSpan ℝ s h0)
    convert this using 1
    ext j
    simp
  have := AffineSubspace.vadd_mem_of_mem_direction hv (subset_affineSpan ℝ s h0)
  simpa [add_comm] using this

/-- A nonempty subset of `ℝ^ι` that is closed under affine combinations and contains, around each
of its points, a rational affine subspace through that point, is a rational affine subspace. -/
private lemma isRat_of_local [Fintype ι] {C : Set (ι → ℝ)} (hne : C.Nonempty)
    (hC : ∀ x ∈ C, ∀ y ∈ C, ∀ z ∈ C, ∀ r : ℝ, r • (x - y) + z ∈ C)
    (hloc : ∀ b ∈ C, ∃ W, IsRationalAffineSubspace W ∧ b ∈ W ∧ W ⊆ C) :
    IsRationalAffineSubspace C := by
  classical
  let Cs : AffineSubspace ℝ (ι → ℝ) :=
    { carrier := C
      smul_vsub_vadd_mem' := fun r _ _ _ hx hy hz => hC _ hx _ hy _ hz r }
  set s : Set (ι → ℝ) := {x | x ∈ C ∧ ∃ q : ι → ℚ, x = fun j => (q j : ℝ)} with hs
  have hspan : affineSpan ℝ s = Cs := by
    refine le_antisymm (affineSpan_le.mpr fun x hx => hx.1) fun b hb => ?_
    obtain ⟨W, hW, hbW, hWC⟩ := hloc b hb
    refine affineSpan_mono ℝ ?_ (subset_affineSpan_rat hW hbW)
    exact fun x hx => ⟨hWC hx.1, hx.2⟩
  have hsne : s.Nonempty := by
    obtain ⟨b, hb⟩ := hne
    obtain ⟨W, hW, hbW, hWC⟩ := hloc b hb
    have : ((affineSpan ℝ {x | x ∈ W ∧ ∃ q : ι → ℚ, x = fun j => (q j : ℝ)} :
        AffineSubspace ℝ (ι → ℝ)) : Set (ι → ℝ)).Nonempty :=
      ⟨b, subset_affineSpan_rat hW hbW⟩
    obtain ⟨x, hx⟩ := (affineSpan_nonempty ℝ).mp this
    exact ⟨x, hWC hx.1, hx.2⟩
  obtain ⟨t, hts, htspan, htind⟩ := exists_affineIndependent ℝ (ι → ℝ) s
  have htfin : t.Finite := finite_set_of_fin_dim_affineIndependent ℝ htind
  have htcast : t ⊆ (fun q : ι → ℚ => fun j => (q j : ℝ)) '' Set.univ := by
    intro x hx
    obtain ⟨_, q, rfl⟩ := hts hx
    exact ⟨q, trivial, rfl⟩
  obtain ⟨u, -, hu⟩ := Set.subset_image_iff.mp htcast
  have hcastinj : Function.Injective (fun q : ι → ℚ => fun j => (q j : ℝ)) := by
    intro a b h
    ext j
    have := congrFun h j
    simpa using this
  have hufin : u.Finite := Set.Finite.of_finite_image (hu ▸ htfin) hcastinj.injOn
  have htne : t.Nonempty := by
    have : ((affineSpan ℝ t : AffineSubspace ℝ (ι → ℝ)) : Set (ι → ℝ)).Nonempty := by
      rw [htspan]; exact (affineSpan_nonempty ℝ).mpr hsne
    exact (affineSpan_nonempty ℝ).mp this
  have hune : hufin.toFinset.Nonempty := by
    obtain ⟨x, hx⟩ := htne
    rw [← hu] at hx
    obtain ⟨q, hq, -⟩ := hx
    exact ⟨q, hufin.mem_toFinset.mpr hq⟩
  have := isRat_affineSpan_finset hufin.toFinset hune
  rwa [Set.Finite.coe_toFinset, hu, htspan, hspan] at this

end Euclid

end MMP.BCHM

namespace MMP.Mori

section Coefficients

variable {X : Scheme.{u}}

private lemma sum_single_apply_of_mem {α R : Type*} [AddCommMonoid R] (S : Finset α) (c : S → R)
    {P : α} (h : P ∈ S) : (∑ i : S, Finsupp.single i.1 (c i) : α →₀ R) P = c ⟨P, h⟩ := by
  classical
  rw [Finsupp.finset_sum_apply, Finset.sum_eq_single ⟨P, h⟩]
  · simp
  · intro b _ hb
    have : P ≠ b.1 := fun h' => hb (Subtype.ext h'.symm)
    simp [Finsupp.single_apply, this.symm]
  · simp

private lemma sum_single_apply_of_not_mem {α R : Type*} [AddCommMonoid R] (S : Finset α)
    (c : S → R) {P : α} (h : P ∉ S) : (∑ i : S, Finsupp.single i.1 (c i) : α →₀ R) P = 0 := by
  classical
  rw [Finsupp.finset_sum_apply]
  refine Finset.sum_eq_zero fun i _ => ?_
  have : i.1 ≠ P := fun h' => h (h' ▸ i.2)
  simp [Finsupp.single_apply, this]

/-- The `ℝ`-divisor with coefficients `c i` along the prime divisors `i ∈ S`. -/
private noncomputable def coeffsToDivisor (S : Finset (PrimeDivisor X)) :
    (S → ℝ) →ₗ[ℝ] RDivisor X :=
  Fintype.linearCombination ℝ (fun i : S => (Finsupp.single i.1 (1 : ℝ) : RDivisor X))

private lemma coeffsToDivisor_eq (S : Finset (PrimeDivisor X)) (c : S → ℝ) :
    coeffsToDivisor S c = ∑ i : S, Finsupp.single i.1 (c i) := by
  simp [coeffsToDivisor, Fintype.linearCombination_apply]

private lemma toRDivisor_eq_coeffsToDivisor (S : Finset (PrimeDivisor X)) {D : QDivisor X}
    (hD : ∀ P, P ∉ S → D P = 0) :
    QDivisor.toRDivisor D = coeffsToDivisor S (fun i => (D i.1 : ℝ)) := by
  refine Finsupp.ext fun P => ?_
  rw [coeffsToDivisor_eq]
  by_cases hP : P ∈ S
  · rw [sum_single_apply_of_mem S _ hP]
    rfl
  · rw [sum_single_apply_of_not_mem S _ hP]
    show ((D P : ℚ) : ℝ) = 0
    simp [hD P hP]

/-- The `ℚ`-divisor with coefficients `q i` along the prime divisors `i ∈ S`. -/
private noncomputable def coeffsToQDivisor (S : Finset (PrimeDivisor X)) (q : S → ℚ) :
    QDivisor X :=
  ∑ i : S, Finsupp.single i.1 (q i)

private lemma toRDivisor_coeffsToQDivisor (S : Finset (PrimeDivisor X)) (q : S → ℚ) :
    QDivisor.toRDivisor (coeffsToQDivisor S q) = coeffsToDivisor S (fun i => (q i : ℝ)) := by
  refine Finsupp.ext fun P => ?_
  rw [coeffsToDivisor_eq]
  by_cases hP : P ∈ S
  · rw [sum_single_apply_of_mem S _ hP]
    show ((coeffsToQDivisor S q P : ℚ) : ℝ) = _
    rw [coeffsToQDivisor, sum_single_apply_of_mem S _ hP]
  · rw [sum_single_apply_of_not_mem S _ hP]
    show ((coeffsToQDivisor S q P : ℚ) : ℝ) = 0
    rw [coeffsToQDivisor, sum_single_apply_of_not_mem S _ hP]; simp

private lemma isCartierCombination_smul_sub_add {X : Scheme.{u}} [IsLocallyNoetherian X]
    [IsNormal X] {K : Divisor X} (S : Finset (PrimeDivisor X)) {x y z : S → ℝ}
    (hx : IsCartierCombination (Divisor.toRDivisor K + coeffsToDivisor S x))
    (hy : IsCartierCombination (Divisor.toRDivisor K + coeffsToDivisor S y))
    (hz : IsCartierCombination (Divisor.toRDivisor K + coeffsToDivisor S z)) (r : ℝ) :
    IsCartierCombination (Divisor.toRDivisor K + coeffsToDivisor S (r • (x - y) + z)) := by
  have := (hx.smul_add_smul hy r (-r)).smul_add_smul hz 1 1
  convert this using 1
  simp only [map_add, map_smul, map_sub]
  module

private lemma exists_rat_subset_cartier_locus {k : Type u} [Field k] {X : Scheme.{u}}
    {sX : X ⟶ Spec (.of k)} [IsLocallyNoetherian X] [IsNormal X] (hX : IsNormalVariety k sX)
    {n : ℕ} {K : Divisor X} (hK : K.IsCanonicalDivisor sX n) (S : Finset (PrimeDivisor X))
    {V' : Set (S → ℝ)} (hV' : MMP.BCHM.IsRationalAffineSubspace V') :
    ∀ b ∈ {c | c ∈ V' ∧ IsCartierCombination (Divisor.toRDivisor K + coeffsToDivisor S c)},
      ∃ W, MMP.BCHM.IsRationalAffineSubspace W ∧ b ∈ W ∧
        W ⊆ {c | c ∈ V' ∧ IsCartierCombination (Divisor.toRDivisor K + coeffsToDivisor S c)} := by
  rintro b ⟨hbV, hb⟩
  obtain ⟨Vb, b₀, p', w, hVb, hbVb, hall, -, -⟩ :=
    MMP.Fourfold.exists_rat_affineSubspace_isCartierCombination_and_coeff_pullback_affine
      sX hX hK (fun i : S => i.1) b (by rwa [← coeffsToDivisor_eq])
  subst hVb
  have hVbrat : MMP.BCHM.IsRationalAffineSubspace
      (AffineSubspace.mk' (fun i => (b₀ i : ℝ))
        (Submodule.span ℝ (Set.range fun j i => (w j i : ℝ))) : Set (S → ℝ)) :=
    ⟨p', b₀, w, (MMP.BCHM.range_param_eq_mk' (fun i => (b₀ i : ℝ))
      (fun j i => (w j i : ℝ))).symm ▸ rfl⟩
  refine ⟨_, MMP.BCHM.IsRationalAffineSubspace.inter hVbrat hV' ⟨b, hbVb, hbV⟩,
    ⟨hbVb, hbV⟩, ?_⟩
  rintro c ⟨hcVb, hcV'⟩
  exact ⟨hcV', by rw [coeffsToDivisor_eq]; exact hall c hcVb⟩

end Coefficients

/-- **The `ℝ`-Cartier locus is rational.** Let `X` be a normal variety over `k` with canonical
divisor `K`, and `V` a rational affine subspace of the `ℝ`-divisors on `X`. Then the set of
`B ∈ V` such that `K + B` is `ℝ`-Cartier is either empty or a rational affine subspace. -/
@[mmp "lem_bcv_cartier_locus_rational"]
public theorem RDivisor.IsRationalAffineSubspace.eq_empty_or_isRationalAffineSubspace_sep
    {k : Type u} [Field k] {X : Scheme.{u}} {sX : X ⟶ Spec (.of k)} [IsLocallyNoetherian X]
    [IsNormal X] (hX : IsNormalVariety k sX) {n : ℕ} {K : Divisor X}
    (hK : K.IsCanonicalDivisor sX n) {V : Set (RDivisor X)}
    (hV : RDivisor.IsRationalAffineSubspace V) :
    {B ∈ V | IsCartierCombination (Divisor.toRDivisor K + B)} = ∅ ∨
      RDivisor.IsRationalAffineSubspace
        {B ∈ V | IsCartierCombination (Divisor.toRDivisor K + B)} := by
  classical
  obtain ⟨p, D₀, D, rfl⟩ := hV
  set S : Finset (PrimeDivisor X) :=
    D₀.support ∪ Finset.univ.biUnion (fun i => (D i).support) with hS
  have hD₀ : ∀ P, P ∉ S → D₀ P = 0 := fun P hP => by
    by_contra h
    exact hP (Finset.mem_union_left _ (Finsupp.mem_support_iff.mpr h))
  have hDi : ∀ i P, P ∉ S → D i P = 0 := fun i P hP => by
    by_contra h
    exact hP (Finset.mem_union_right _
      (Finset.mem_biUnion.mpr ⟨i, Finset.mem_univ _, Finsupp.mem_support_iff.mpr h⟩))
  let d₀ : S → ℚ := fun i => D₀ i.1
  let d : Fin p → S → ℚ := fun j i => D j i.1
  let V' : Set (S → ℝ) := Set.range fun t : Fin p → ℝ =>
    (fun j => (d₀ j : ℝ)) + ∑ i, t i • fun j => (d i j : ℝ)
  have hV' : MMP.BCHM.IsRationalAffineSubspace V' := ⟨p, d₀, d, rfl⟩
  have hparam : ∀ t : Fin p → ℝ,
      QDivisor.toRDivisor D₀ + ∑ i, t i • QDivisor.toRDivisor (D i) =
        coeffsToDivisor S ((fun j => (d₀ j : ℝ)) + ∑ i, t i • fun j => (d i j : ℝ)) := by
    intro t
    rw [map_add, map_sum, toRDivisor_eq_coeffsToDivisor S hD₀]
    congr 1
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [map_smul, toRDivisor_eq_coeffsToDivisor S (hDi i)]
  let C' : Set (S → ℝ) :=
    {c | c ∈ V' ∧ IsCartierCombination (Divisor.toRDivisor K + coeffsToDivisor S c)}
  have hset : {B ∈ Set.range (fun t : Fin p → ℝ =>
      QDivisor.toRDivisor D₀ + ∑ i, t i • QDivisor.toRDivisor (D i)) |
        IsCartierCombination (Divisor.toRDivisor K + B)} = coeffsToDivisor S '' C' := by
    ext B
    constructor
    · rintro ⟨⟨t, rfl⟩, hc⟩
      have hc' : IsCartierCombination (Divisor.toRDivisor K + coeffsToDivisor S
          ((fun j => (d₀ j : ℝ)) + ∑ i, t i • fun j => (d i j : ℝ))) := by
        rw [← hparam t]; exact hc
      exact ⟨_, ⟨⟨t, rfl⟩, hc'⟩, (hparam t).symm⟩
    · rintro ⟨c, ⟨⟨t, rfl⟩, hc⟩, rfl⟩
      exact ⟨⟨t, hparam t⟩, hc⟩
  rw [hset]
  by_cases hne : C'.Nonempty
  · right
    have hclosed : ∀ x ∈ C', ∀ y ∈ C', ∀ z ∈ C', ∀ r : ℝ, r • (x - y) + z ∈ C' :=
      fun x hx y hy z hz r => ⟨MMP.BCHM.closed_of_isRat hV' hx.1 hy.1 hz.1 r,
        isCartierCombination_smul_sub_add S hx.2 hy.2 hz.2 r⟩
    have hloc := exists_rat_subset_cartier_locus hX hK S hV'
    obtain ⟨p', e₀, e, he⟩ := MMP.BCHM.isRat_of_local hne hclosed hloc
    refine ⟨p', coeffsToQDivisor S e₀, fun i => coeffsToQDivisor S (e i), ?_⟩
    rw [he, ← Set.range_comp]
    congr 1
    funext t
    simp only [Function.comp, map_add, map_sum, map_smul, toRDivisor_coeffsToQDivisor]
  · left
    rw [Set.not_nonempty_iff_eq_empty.mp hne]
    simp

end MMP.Mori
