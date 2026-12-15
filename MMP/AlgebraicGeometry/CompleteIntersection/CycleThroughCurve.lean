module
public import Mathlib
public import MMP.Attr
public import MMP.AlgebraicGeometry.Intersection.RCartierCurveDegree
public import MMP.AlgebraicGeometry.Intersection.AmpleCycleThroughCurve
public import MMP.AlgebraicGeometry.Cohomology.ProperCoherentSections
import MMP.Topology.KrullDimensionProperClosed
import MMP.AlgebraicGeometry.Curves.Maps.Injectivity
import MMP.AlgebraicGeometry.Intersection.DegreeZeroCurveVanishing

/-!
# An ample complete-intersection cycle through a curve, with very general residual curves

Let `X` be a normal projective variety of dimension `n ≥ 2` over an uncountable field `k`, `H` an
ample Cartier divisor on `X`, `C ⊆ X` an integral curve and `(F_i)` a countable family of proper
closed subsets of `X`. Cutting `X` successively by `n - 1` sections of `𝒪_X(pH)` which vanish on
`C`, each chosen outside countably many proper linear subspaces, produces an effective `1`-cycle
`e C + ∑ⱼ zⱼ Zⱼ` with `e ≥ 1`, whose residual curves `Zⱼ ≠ C` lie in no `F_i`, and which is
numerically equal to `(pH)^{n-1}`: for every Cartier divisor `N` on `X`,
`(N · (pH)^{n-1}) = e (N · C) + ∑ⱼ zⱼ (N · Zⱼ)`.

## Main results

* `Mori.Divisor.exists_oneCycle_intersectionNumberOn_nsmul_eq_of_forall_notMem`: the existence of
  `p ≥ 1`, `e ≥ 1` and an effective integral `1`-cycle `Z`, with components different from `C` and
  not contained in any `F_i`, such that `(N · (pH)^{n-1}) = e (N · C) + (N · Z)`.

## Implementation notes

The dimension is written `n + 2`, so that `dim X ≥ 2` is built in and the number of copies of `pH`
is `n + 1`. The residual curves `Z₁, …, Z_s` with multiplicities `z₁, …, z_s ≥ 1` are recorded as
an effective integral `1`-cycle `Z = ∑ⱼ zⱼ Zⱼ` (`Mori.OneCycle ℤ sX`) whose components are the
`Zⱼ`; repeated curves are merged by adding their multiplicities, so the components are distinct and
their coefficients are positive. All intersection numbers are `Mori.Divisor.intersectionNumberOn`:
`(N · (pH)^{n+1})` is that of the family `(N, pH, …, pH)` on `X` itself, and `(N · D)` that of the
one-element family `(N)` on the curve `D`. A curve `D` is not contained in the closed set `F_i`
exactly when its generic point `D.point` is not in `F_i`. The family `(F_i)` is indexed by an
arbitrary countable type rather than by `ℕ`. Ampleness of `H` is ampleness over `Spec k`
(`Flips.IsRelativelyAmpleCartier`). In [KollarMori] the base field is `ℂ`; the argument only uses
that `k` is uncountable, so that a finite-dimensional `k`-vector space is not a countable union of
proper subspaces.

## References

* [J. Kollár, S. Mori, *Birational geometry of algebraic varieties*][KollarMori], 1.33–1.36, 3.5
-/

open CategoryTheory AlgebraicGeometry

universe u v

namespace MMP.Mori

open TopologicalSpace Opposite

/-! ### A finite-dimensional vector space is not a countable union of proper subspaces -/

private theorem exists_forall_notMem_of_ne_top {k V : Type*} [Field k] [Uncountable k]
    [AddCommGroup V] [Module k V] [FiniteDimensional k V] {ι : Type*} [Countable ι]
    (W : ι → Submodule k V) (hW : ∀ i, W i ≠ ⊤) : ∃ v : V, ∀ i, v ∉ W i := by
  classical
  let b := Module.finBasis k V
  let v : k → V := fun t => ∑ j : Fin (Module.finrank k V), t ^ (j : ℕ) • b j
  have key : ∀ i, ∃ P : Polynomial k, P ≠ 0 ∧ ∀ t, v t ∈ W i → P.eval t = 0 := by
    intro i
    obtain ⟨f, hf, hle⟩ := Submodule.exists_le_ker_of_lt_top (W i) (lt_top_iff_ne_top.mpr (hW i))
    refine ⟨∑ j : Fin (Module.finrank k V), Polynomial.C (f (b j)) * Polynomial.X ^ (j : ℕ),
      ?_, fun t ht => ?_⟩
    · intro h0
      apply hf
      apply b.ext
      intro j
      have := congrArg (fun P => Polynomial.coeff P (j : ℕ)) h0
      simp only [Polynomial.finset_sum_coeff, Polynomial.coeff_C_mul, Polynomial.coeff_X_pow,
        Polynomial.coeff_zero] at this
      rw [Finset.sum_eq_single j] at this
      · simpa using this
      · intro a _ haj
        have : (j : ℕ) ≠ a := fun h => haj (Fin.ext h.symm)
        simp [this]
      · simp
    · have := hle ht
      simp only [LinearMap.mem_ker, v, map_sum, map_smul, smul_eq_mul] at this
      simp only [Polynomial.eval_finset_sum, Polynomial.eval_mul, Polynomial.eval_C,
        Polynomial.eval_pow, Polynomial.eval_X]
      rw [← this]
      exact Finset.sum_congr rfl fun j _ => mul_comm _ _
  choose P hP hPv using key
  have hcount : (⋃ i, {t : k | (P i).IsRoot t}).Countable :=
    Set.countable_iUnion fun i => (Polynomial.finite_setOf_isRoot (hP i)).countable
  obtain ⟨t, ht⟩ : ∃ t : k, t ∉ ⋃ i, {t : k | (P i).IsRoot t} := by
    by_contra h
    push Not at h
    exact Set.not_countable_univ (α := k) (hcount.mono fun t _ => h t)
  refine ⟨v t, fun i hi => ht (Set.mem_iUnion.mpr ⟨i, ?_⟩)⟩
  exact hPv i t hi

private theorem exists_mem_forall_notMem_of_not_le {k V : Type*} [Field k] [Uncountable k]
    [AddCommGroup V] [Module k V] [FiniteDimensional k V] {ι : Type*} [Countable ι]
    (U : Submodule k V) (W : ι → Submodule k V) (hW : ∀ i, ¬ U ≤ W i) :
    ∃ v ∈ U, ∀ i, v ∉ W i := by
  obtain ⟨v, hv⟩ := exists_forall_notMem_of_ne_top (k := k) (V := U) (ι := ι)
    (fun i => (W i).comap U.subtype) fun i h => hW i fun x hx => by
      have : (⟨x, hx⟩ : U) ∈ (W i).comap U.subtype := h ▸ Submodule.mem_top
      exact this
  exact ⟨v, v.2, hv⟩

/-! ### Sections of an invertible sheaf avoiding countably many points -/

private theorem finiteDimensional_globalSections' (k : Type u) [Field k] {X : Scheme.{u}}
    (sX : X ⟶ Spec (.of k)) [IsProper sX] [IsLocallyNoetherian X] (F : X.Modules)
    [Stacks.Ample.IsInvertibleModule X F] :
    letI := Module.compHom Γ(F, ⊤) ((Scheme.ΓSpecIso (.of k)).inv ≫ sX.appLE ⊤ ⊤ (by simp)).hom
    FiniteDimensional k Γ(F, ⊤) := by
  have hinv : AlgebraicGeometry.SheafOfModules.IsInvertible X.presheaf X.ringCatSheaf.2 F :=
    ‹Stacks.Ample.IsInvertibleModule X F›
  have : F.IsCoherent := Stacks.AlgebraicGeometry.CoherentKernel.isCoherent_of_isInvertible X F
  have := (MMP.finiteDimensional_and_isZero_cohomologyOverField_of_isProper k sX F).1 0
  have e := (cohomologyOverFieldZeroLinearIso k sX F).toLinearEquiv
  have key : ∀ φ : k →+* Γ(X, ⊤),
      φ = ((Scheme.ΓSpecIso (.of k)).inv ≫ sX.appLE ⊤ ⊤ (by simp)).hom →
        (letI := Module.compHom Γ(F, ⊤) φ; FiniteDimensional k Γ(F, ⊤)) := by
    rintro φ rfl
    have h := Module.Finite.equiv e
    exact h
  exact key _ rfl

/-- Over an uncountable field, if for each `y` in a countable set `Q` some global section of an
invertible sheaf on a proper `k`-scheme vanishes at `c` but not at `y`, then one global section
vanishes at `c` and at no point of `Q`. -/
private theorem exists_section_avoiding (k : Type u) [Field k] [Uncountable k] {X : Scheme.{u}}
    (sX : X ⟶ Spec (.of k)) [IsProper sX] [IsLocallyNoetherian X] (M : X.Modules)
    [Stacks.Ample.IsInvertibleModule X M] (c : X) (Q : Set X) (hQ : Q.Countable)
    (hsec : ∀ y ∈ Q, ∃ σ : Γ(M, ⊤), y ∈ Stacks.Ample.nonvanishingLocus M σ ∧
      c ∉ Stacks.Ample.nonvanishingLocus M σ) :
    ∃ σ : Γ(M, ⊤), c ∉ Stacks.Ample.nonvanishingLocus M σ ∧
      ∀ y ∈ Q, y ∈ Stacks.Ample.nonvanishingLocus M σ := by
  classical
  haveI : Countable Q := hQ.to_subtype
  set φ : k →+* Γ(X, ⊤) := ((Scheme.ΓSpecIso (.of k)).inv ≫ sX.appLE ⊤ ⊤ (by simp)).hom with hφ
  letI : Module k Γ(M, ⊤) := Module.compHom Γ(M, ⊤) φ
  haveI : FiniteDimensional k Γ(M, ⊤) := finiteDimensional_globalSections' k sX M
  let S : X → Submodule k Γ(M, ⊤) := fun y =>
    { carrier := {σ | y ∉ Stacks.Ample.nonvanishingLocus M σ}
      add_mem' := fun {a b} ha hb => by
        simp only [Set.mem_setOf_eq, Stacks.Ample.mem_nonvanishingLocus_iff, not_not] at ha hb ⊢
        rw [map_add]
        exact add_mem ha hb
      zero_mem' := by
        simp [Stacks.Ample.mem_nonvanishingLocus_iff]
      smul_mem' := fun a σ hσ => by
        simp only [Set.mem_setOf_eq] at hσ ⊢
        intro h
        exact hσ ((MMP.Fourfold.mem_nonvanishingLocus_smul_iff M (φ a) σ y).1 h).2 }
  obtain ⟨v, hvU, hv⟩ := exists_mem_forall_notMem_of_not_le (S c) (fun y : Q => S y)
    (fun y h => by
      obtain ⟨σ, h1, h2⟩ := hsec y y.2
      exact (h h2) h1)
  exact ⟨v, hvU, fun y hy => by simpa [S] using hv ⟨y, hy⟩⟩

/-! ### Maximal points of a closed set -/

/-- In a noetherian space, a closed set has finitely many maximal points for generization, the
generic points of its irreducible components. -/
private theorem finite_maximalPoints {X : Type*} [TopologicalSpace X] [NoetherianSpace X]
    [QuasiSober X] [T0Space X] {S : Set X} (hS : IsClosed S) :
    {x | x ∈ S ∧ ∀ y ∈ S, y ⤳ x → x = y}.Finite := by
  obtain ⟨T, hTfin, hTcl, hTirr, hST⟩ := NoetherianSpace.exists_finite_set_isClosed_irreducible hS
  have hsub : ∀ t : Set X, {x | IsGenericPoint x t}.Subsingleton := fun t a ha b hb => ha.eq hb
  refine (hTfin.biUnion (t := fun t => {x | IsGenericPoint x t}) fun t _ =>
    (hsub t).finite).subset ?_
  rintro x ⟨hxS, hmax⟩
  have hxS' := hxS
  rw [hST] at hxS'
  obtain ⟨t, htT, hxt⟩ := hxS'
  refine Set.mem_biUnion htT ?_
  have hg : IsGenericPoint (hTirr t htT).genericPoint t := by
    have := (hTirr t htT).isGenericPoint_genericPoint_closure
    rwa [(hTcl t htT).closure_eq] at this
  have hy : (hTirr t htT).genericPoint ∈ S := by
    rw [hST]; exact ⟨t, htT, hg.mem⟩
  have hsp : (hTirr t htT).genericPoint ⤳ x := by
    rw [specializes_iff_mem_closure]; rw [hg.def] at *; exact hxt
  have := hmax _ hy hsp
  rw [this]
  exact hg

/-- The points of `Y` lying in some `F j` and maximal for generization in `Y ∩ F j`: the generic
points of the irreducible components of the sets `Y ∩ F j`. -/
private def badPts {X : Type*} [TopologicalSpace X] {ι : Type*} (F : ι → Set X) (Y : Set X) :
    Set X :=
  ⋃ j, {x | x ∈ Y ∩ F j ∧ ∀ y ∈ Y ∩ F j, y ⤳ x → x = y}

private theorem countable_badPts {X : Type*} [TopologicalSpace X] [NoetherianSpace X]
    [QuasiSober X] [T0Space X] {ι : Type*} [Countable ι] (F : ι → Set X)
    (hFc : ∀ j, IsClosed (F j)) {Y : Set X} (hY : IsClosed Y) : (badPts F Y).Countable :=
  Set.countable_iUnion fun j => (finite_maximalPoints (hY.inter (hFc j))).countable

/-! ### Dimension lemmas -/

private theorem notMem_between {m : ℕ} {b : WithBot ℕ∞} (h1 : (m : WithBot ℕ∞) < b)
    (h2 : b < ((m + 1 : ℕ) : WithBot ℕ∞)) : False := by
  induction b using WithBot.recBotCoe with
  | bot => exact absurd h1 (by simp)
  | coe b =>
    induction b using ENat.recTopCoe with
    | top => exact absurd h2 (by simp)
    | coe n =>
      have h1' : m < n := by exact_mod_cast h1
      have h2' : n < m + 1 := by exact_mod_cast h2
      omega

private theorem ne_top_nat (m : ℕ) : ((m : ℕ) : WithBot ℕ∞) ≠ ⊤ := by
  intro h
  have : ((m : ℕ∞) : WithBot ℕ∞) = ((⊤ : ℕ∞) : WithBot ℕ∞) := h
  exact ENat.coe_ne_top m (WithBot.coe_injective this)

private theorem closure_genericPoint_eq_range {X Z : Scheme} [IsIntegral Z] (i : Z ⟶ X)
    [IsClosedImmersion i] :
    closure ({i (genericPoint Z)} : Set X) = (Set.range i : Set X) := by
  apply subset_antisymm
  · exact closure_minimal (Set.singleton_subset_iff.mpr ⟨_, rfl⟩)
      i.isClosedEmbedding.isClosed_range
  · rintro _ ⟨z, rfl⟩
    have : z ∈ closure ({genericPoint Z} : Set Z) := by
      rw [(genericPoint_spec Z).def]; trivial
    have h : i z ∈ closure (i '' ({genericPoint Z} : Set Z)) :=
      image_closure_subset_closure_image i.continuous ⟨z, this, rfl⟩
    rwa [Set.image_singleton] at h

private theorem topologicalKrullDim_closure_curve {k : Type u} [Field k] {X : Scheme}
    {sX : X ⟶ Spec (.of k)} [IsProper sX] (C : ProperCurve sX) :
    topologicalKrullDim (closure ({C.point} : Set X)) = 1 := by
  rw [← C.dim_eq, ← topologicalKrullDim_support_eq,
    Scheme.IdealSheafData.coe_support_vanishingIdeal, Closeds.coe_closure]

attribute [-instance] AlgebraicGeometry.IsVariety.toIsIntegral

attribute [local instance] isInvertible_finCons

/-- The family `(M, …, M, N)` of `r + 1` modules, with `N` in the last slot. -/
private def fam {X : Scheme} (M N : X.Modules) (r : ℕ) : Fin (r + 1) → X.Modules :=
  fun j => if (j : ℕ) = r then N else M

private instance fam_isInvertible {X : Scheme} (M N : X.Modules)
    [hM : SheafOfModules.IsInvertible X.presheaf X.ringCatSheaf.2 M]
    [hN : SheafOfModules.IsInvertible X.presheaf X.ringCatSheaf.2 N] (r : ℕ) (j : Fin (r + 1)) :
    SheafOfModules.IsInvertible X.presheaf X.ringCatSheaf.2 (fam M N r j) := by
  unfold fam
  split_ifs
  · exact hN
  · exact hM

/-- A point of `X` is admissible if it is the generic point of the curve `C` or lies in none of
the sets `F j`. -/
private def Ok {k : Type u} [Field k] {X : Scheme} {sX : X ⟶ Spec (.of k)} [IsProper sX]
    (C : ProperCurve sX) {ι : Type*} (F : ι → Set X) (x : X) : Prop :=
  x = C.point ∨ ∀ j, x ∉ F j

/-- The intersection numbers of `(M, …, M, N)` against `i : Z ⟶ X` are those of an effective
`1`-cycle, which contains `C` with positive coefficient when `C` lies in the image of `i`, and
whose components other than `C` lie in no `F j`; this is required when the generic point of `Z`
is admissible. -/
private def Good {k : Type u} [Field k] {X : Scheme} (sX : X ⟶ Spec (.of k))
    [IsProper sX] (M : X.Modules) [SheafOfModules.IsInvertible X.presheaf X.ringCatSheaf.2 M]
    (C : ProperCurve sX) {ι : Type*} (F : ι → Set X) (r : ℕ) {Z : Scheme} (i : Z ⟶ X)
    [IsClosedImmersion i] [IsIntegral Z]
    (hZ : topologicalKrullDim Z ≤ ((r + 1 : ℕ) : WithBot ℕ∞)) : Prop :=
  Ok C F (i (genericPoint Z)) →
    ∃ Γ : OneCycle ℤ sX, 0 ≤ Γ ∧ (C.point ∈ Set.range i → 1 ≤ Γ C) ∧
      (∀ D : ProperCurve sX, D ≠ C → Γ D ≠ 0 → ∀ j, D.point ∉ F j) ∧
      ∀ (N : X.Modules) [SheafOfModules.IsInvertible X.presheaf X.ringCatSheaf.2 N],
        intersectionNumber k sX i (r + 1) hZ (fam M N r) = OneCycle.degree ℤ sX N Γ

/-! ### Transcendence degrees of residue fields -/

/-- The transcendence degree over `k` of the residue field at `x` of a `k`-scheme. -/
private noncomputable def td (k : Type u) [Field k] {X : Scheme} (f : X ⟶ Spec (.of k))
    (x : X) : ℕ∞ :=
  letI : Algebra k (X.residueField x) :=
    ((Scheme.ΓSpecIso (.of k)).inv ≫ f.appTop ≫ X.Γevaluation x).hom.toAlgebra
  Cardinal.toENat (Algebra.trdeg k (X.residueField x))

private theorem td_comp (k : Type u) [Field k] {X Y : Scheme} (f : X ⟶ Spec (.of k))
    (i : Y ⟶ X) [SurjectiveOnStalks i] (y : Y) : td k (i ≫ f) y = td k f (i y) :=
  congrArg Cardinal.toENat (trdeg_residueField_of_surjectiveOnStalks k f i y).symm

private theorem dim_eq_td (k : Type u) [Field k] (X : Scheme) (f : X ⟶ Spec (.of k))
    [IrreducibleSpace X] [LocallyOfFiniteType f] (x : X) (hx : IsGenericPoint x Set.univ) :
    topologicalKrullDim X = (td k f x : WithBot ℕ∞) :=
  topologicalKrullDim_eq_trdeg_residueField k X f x hx

private theorem dim_eq_td_add (k : Type u) [Field k] (X : Scheme)
    (f : X ⟶ Spec (.of k)) [IrreducibleSpace X] [LocallyOfFiniteType f] (x : X) :
    topologicalKrullDim X = (td k f x : WithBot ℕ∞) + ringKrullDim (X.presheaf.stalk x) :=
  (topologicalKrullDim_eq_topologicalKrullDimAt_of_irreducible k X f x).trans
    (topologicalKrullDimAt_eq_trdeg_add_krullDim_stalk k X f x)

/-- The reduced closed subscheme on `{y}⁻` has dimension `trdeg_k κ(y)`. -/
private theorem dim_closure_eq_td (k : Type u) [Field k] {X : Scheme}
    (f : X ⟶ Spec (.of k)) [LocallyOfFiniteType f] (y : X) :
    topologicalKrullDim
        (Scheme.IdealSheafData.vanishingIdeal (Closeds.closure ({y} : Set X))).subscheme =
      (td k f y : WithBot ℕ∞) := by
  haveI := Scheme.IdealSheafData.isIntegral_subscheme_vanishingIdeal_closure y
  rw [dim_eq_td k _ ((Scheme.IdealSheafData.vanishingIdeal
      (Closeds.closure ({y} : Set X))).subschemeι ≫ f) _ (genericPoint_spec _), td_comp,
    Scheme.IdealSheafData.subschemeι_genericPoint_vanishingIdeal_closure]

/-- Cancellation in `WithBot ℕ∞`: `(a + 1 : ℕ) = b + 1` forces `b = a`. -/
private theorem td_eq_of_eq_add_one {a : ℕ} {b : ℕ∞}
    (h : ((a + 1 : ℕ) : WithBot ℕ∞) = (b : WithBot ℕ∞) + 1) : b = a := by
  have h' : ((a + 1 : ℕ) : WithBot ℕ∞) = ((b + 1 : ℕ∞) : WithBot ℕ∞) := by
    rw [h]; rfl
  have h'' : ((a + 1 : ℕ) : ℕ∞) = b + 1 := WithBot.coe_injective h'
  induction b using ENat.recTopCoe with
  | top => simp at h''
  | coe n =>
    have : a + 1 = n + 1 := by exact_mod_cast h''
    exact_mod_cast (by omega : n = a)

/-- Cancellation in `WithBot ℕ∞`: `a = a + ρ` with `0 ≤ ρ` forces `ρ = 0`. -/
private theorem ringKrullDim_eq_zero_of_eq_add {a : ℕ} {b : ℕ∞} {ρ : WithBot ℕ∞} (hρ : 0 ≤ ρ)
    (hb : b = a) (h : (a : WithBot ℕ∞) = (b : WithBot ℕ∞) + ρ) : ρ = 0 := by
  subst hb
  induction ρ using WithBot.recBotCoe with
  | bot => exact absurd hρ (by simp)
  | coe m =>
    have h' : ((a : ℕ∞) : WithBot ℕ∞) = (((a : ℕ∞) + m : ℕ∞) : WithBot ℕ∞) := by
      push_cast at h ⊢; exact h
    have h'' : (a : ℕ∞) = a + m := WithBot.coe_injective h'
    induction m using ENat.recTopCoe with
    | top => simp at h''
    | coe n =>
      have : a = a + n := by exact_mod_cast h''
      have hn : n = 0 := by omega
      subst hn; rfl

/-! ### The base case: curves -/

private theorem good_base {k : Type u} [Field k] {X : Scheme} (sX : X ⟶ Spec (.of k))
    [IsProper sX] (M : X.Modules) [SheafOfModules.IsInvertible X.presheaf X.ringCatSheaf.2 M]
    (C : ProperCurve sX) {ι : Type*} (F : ι → Set X) {Z : Scheme} (i : Z ⟶ X)
    [IsClosedImmersion i] [IsIntegral Z]
    (hZ : topologicalKrullDim Z = ((0 + 1 : ℕ) : WithBot ℕ∞)) : Good sX M C F 0 i hZ.le := by
  classical
  intro hok
  set x : X := i (genericPoint Z)
  have hsub : Set.range i ⊆ closure ({x} : Set X) := by
    rintro _ ⟨z, rfl⟩
    have hz : genericPoint Z ⤳ z :=
      specializes_iff_mem_closure.mpr (by rw [(genericPoint_spec Z).def]; trivial)
    exact specializes_iff_mem_closure.mp (hz.map i.continuous)
  have hrange : (Closeds.closure (Set.range i) : Closeds X) = Closeds.closure {x} := by
    apply SetLike.coe_injective
    simp only [Closeds.coe_closure]
    exact subset_antisymm (closure_minimal hsub isClosed_closure)
      (closure_mono (Set.singleton_subset_iff.mpr ⟨_, rfl⟩))
  have hk : (curveSubschemeAtι x).ker = i.ker := by
    rw [Scheme.IdealSheafData.ker_subschemeι, Scheme.Hom.ker_eq_vanishingIdeal_closure_range, hrange]
  haveI := IsClosedImmersion.isIso_lift (curveSubschemeAtι x) i hk
  let e : Z ≅ curveSubschemeAt x := asIso (IsClosedImmersion.lift (curveSubschemeAtι x) i hk.le)
  have he : e.hom ≫ curveSubschemeAtι x = i := IsClosedImmersion.lift_fac _ _ _
  have hdimC : topologicalKrullDim (curveSubschemeAt x) = 1 := by
    rw [← IsHomeomorph.topologicalKrullDim_eq _ (Scheme.Hom.homeomorph e.hom).isHomeomorph, hZ]
    rfl
  let C' : ProperCurve sX := ⟨x, isProperCurve_of_isProper sX hdimC⟩
  refine ⟨Finsupp.single C' 1, ?_, ?_, ?_, ?_⟩
  · intro D
    by_cases h : D = C' <;> simp [Finsupp.single_apply, h, eq_comm]
  · rintro ⟨c, hc⟩
    have hCeq : C = C' := by
      have h1 : (td k sX C.point : WithBot ℕ∞) = ((0 + 1 : ℕ) : WithBot ℕ∞) := by
        rw [← dim_closure_eq_td k sX C.point]; exact C.dim_eq
      have hb : td k sX C.point = ((0 + 1 : ℕ) : ℕ∞) := by exact_mod_cast h1
      have h2 := dim_eq_td_add k Z (i ≫ sX) c
      rw [hZ, td_comp, hc] at h2
      have hρ := ringKrullDim_eq_zero_of_eq_add ringKrullDim_nonneg_of_nontrivial hb h2
      rw [ringKrullDim_stalk_eq_coheight] at hρ
      have hmax : IsMax c := Order.coheight_eq_zero.mp (by exact_mod_cast hρ)
      have hspec : genericPoint Z ⤳ c :=
        specializes_iff_mem_closure.mpr (by rw [(genericPoint_spec Z).def]; trivial)
      have hle : c ≤ genericPoint Z := hspec
      have hge : genericPoint Z ≤ c := hmax hle
      have hceq : c = genericPoint Z := (hspec.antisymm hge).symm.eq
      exact ProperCurve.ext (by rw [← hc, hceq])
    simp [hCeq]
  · intro D hDC hD j
    have hDe : D = C' := by
      by_contra h
      apply hD
      simp [Finsupp.single_apply, Ne.symm h]
    subst hDe
    rcases hok with h | h
    · exact absurd (ProperCurve.ext h) hDC
    · exact h j
  · intro N _
    have hfam : fam M N 0 = fun _ => N := by
      funext j
      simp [fam, Fin.val_eq_zero j]
    rw [intersectionNumber_congr_family k sX i (0 + 1) hZ.le hfam]
    rw [intersectionNumber_one_eq_invertibleCurveDegree k sX i hZ.le N]
    rw [OneCycle.degree_apply, Finsupp.sum_single_index (zero_mul _), one_mul]
    exact MMP.Threefold.Resolution.degreeOn_eq_of_iso_comp k sX i C'.ι hZ.le C'.dim_le e he N

/-! ### The inductive step: cutting by a section -/

/-- An integral closed subscheme of dimension at least two does not lie in the curve `C`. -/
private theorem genericPoint_notMem_closure {k : Type u} [Field k] {X : Scheme}
    (sX : X ⟶ Spec (.of k)) [IsProper sX] (C : ProperCurve sX) {Z : Scheme} (i : Z ⟶ X)
    [IsClosedImmersion i] [IsIntegral Z] (r : ℕ)
    (hZ : topologicalKrullDim Z = ((r + 1 + 1 : ℕ) : WithBot ℕ∞)) :
    i (genericPoint Z) ∉ closure ({C.point} : Set X) := by
  intro hmem
  have h1 : topologicalKrullDim Z = (td k sX (i (genericPoint Z)) : WithBot ℕ∞) := by
    rw [dim_eq_td k Z (i ≫ sX) _ (genericPoint_spec Z), td_comp]
  rw [← dim_closure_eq_td k sX, ← topologicalKrullDim_support_eq,
    Scheme.IdealSheafData.coe_support_vanishingIdeal, Closeds.coe_closure] at h1
  have hsub : closure ({i (genericPoint Z)} : Set X) ⊆ closure ({C.point} : Set X) :=
    closure_minimal (Set.singleton_subset_iff.mpr hmem) isClosed_closure
  have h2 : topologicalKrullDim (closure ({C.point} : Set X)) = 1 :=
    topologicalKrullDim_closure_curve C
  have h3 := (Topology.IsEmbedding.inclusion hsub).isInducing.topologicalKrullDim_le
  rw [← h1, h2, hZ] at h3
  have : ((r + 1 + 1 : ℕ) : WithBot ℕ∞) ≤ ((1 : ℕ) : WithBot ℕ∞) := h3
  have : r + 1 + 1 ≤ 1 := by exact_mod_cast this
  omega

private theorem good_step {k : Type u} [Field k] {X : Scheme} (sX : X ⟶ Spec (.of k))
    [IsProper sX] (M : X.Modules) [SheafOfModules.IsInvertible X.presheaf X.ringCatSheaf.2 M]
    (C : ProperCurve sX) {ι : Type*} (F : ι → Set X) (hFc : ∀ j, IsClosed (F j)) (r : ℕ)
    (ih : ∀ {Z : Scheme} (i : Z ⟶ X) [IsClosedImmersion i] [IsIntegral Z]
      (hZ : topologicalKrullDim Z = ((r + 1 : ℕ) : WithBot ℕ∞)), Good sX M C F r i hZ.le)
    {Z : Scheme} (i : Z ⟶ X) [IsClosedImmersion i] [IsIntegral Z]
    (hZ : topologicalKrullDim Z = ((r + 1 + 1 : ℕ) : WithBot ℕ∞))
    (σ : Γ(M, ⊤)) (hσ : i (genericPoint Z) ∈ Stacks.Ample.nonvanishingLocus M σ)
    (hσC : C.point ∉ Stacks.Ample.nonvanishingLocus M σ)
    (hσF : ∀ x ∈ badPts F (Set.range i), x ∉ closure ({C.point} : Set X) →
      x ∈ Stacks.Ample.nonvanishingLocus M σ) :
    Good sX M C F (r + 1) i hZ.le := by
  classical
  intro hok
  haveI : IsLocallyNoetherian X := LocallyOfFiniteType.isLocallyNoetherian sX
  haveI : CompactSpace X := QuasiCompact.compactSpace_of_compactSpace sX
  haveI : IsNoetherian X := ⟨⟩
  haveI : IsLocallyNoetherian Z := LocallyOfFiniteType.isLocallyNoetherian (i ≫ sX)
  have hgenZ : ∀ j, i (genericPoint Z) ∉ F j := by
    rcases hok with h | h
    · exfalso
      refine genericPoint_notMem_closure sX C i r hZ ?_
      rw [h]; exact subset_closure rfl
    · exact h
  set L : Z.Modules := (Scheme.Modules.pullback i).obj M
  haveI : SheafOfModules.IsInvertible Z.sheaf.obj Z.ringCatSheaf.property L :=
    MMP.Mori.isInvertible_pullback_obj i M
  set s := (Stacks.NonvanishingSpelling.sectionsEquiv Z L).symm
    (Stacks.NonvanishingPullback.pullbackGlobalSection i M σ)
  have hs : s.eval (op ⊤) ≠ 0 :=
    MMP.Threefold.Mori.eval_pullbackSection_ne_zero i M σ ⟨_, hσ⟩
  have hreg := isRegularSection_of_eval_top_ne_zero L s hs
  set Dv : Z.IdealSheafData := zeroScheme Z L (s.eval (op ⊤))
  haveI hDv : Stacks.Divisors.IsEffectiveCartierDivisor Dv :=
    (isEffectiveCartierDivisor_zeroScheme_iff_isRegularSection Z L s).2 hreg
  obtain ⟨e, -⟩ := (existsUnique_invertibleSheafIso_zeroScheme Z L s hreg).exists
  have hsupp : Dv.supportSet = (i ⁻¹' Stacks.Ample.nonvanishingLocus M σ)ᶜ := by
    have h1 := nonvanishingLocus_eq_compl_supportSet_zeroScheme L s hs
    have h2 := MMP.Threefold.Mori.nonvanishingLocus_pullbackSection i M σ
    rw [h2] at h1
    rw [h1, compl_compl]
  set P : X.Modules := (Scheme.Modules.pushforward (Dv.subschemeι ≫ i)).obj
    (Stacks.Ample.unitModule Dv.subscheme)
  have hdD : topologicalKrullDim Dv.subscheme ≤ ((r + 1 : ℕ) : WithBot ℕ∞) :=
    topologicalKrullDim_subscheme_le_of_isEffectiveCartierDivisor_of_isProper k sX i (r + 1)
      hZ.le Dv
  have hsuppP : _root_.SheafOfModules.supp P = Set.range (Dv.subschemeι ≫ i) :=
    Stacks.Chow.supp_pushforwardStructureSheaf _
  have hdimP : topologicalKrullDim (_root_.SheafOfModules.supp P) ≤
      ((r + 1 : ℕ) : WithBot ℕ∞) := by
    rw [hsuppP, topologicalKrullDim_range_eq]; exact hdD
  haveI : Finite (DimIntegralSubscheme P (r + 1)) := by
    rcases lt_or_eq_of_le hdimP with hlt | heq
    · haveI := isEmpty_dimIntegralSubscheme_of_topologicalKrullDim_lt P hlt
      infer_instance
    · haveI := finite_topDimIntegralSubscheme k sX P
      exact Finite.of_injective (fun W : DimIntegralSubscheme P (r + 1) =>
        (⟨W.1, W.2.1, W.2.2.1, by rw [heq]; exact W.2.2.2⟩ : TopDimIntegralSubscheme P))
        (fun W W' h => Subtype.ext (congrArg (fun T : TopDimIntegralSubscheme P => T.1) h))
  letI := Fintype.ofFinite (DimIntegralSubscheme P (r + 1))
  have hYcl : IsClosed (Set.range i) := i.isClosedEmbedding.isClosed_range
  have hYirr : IsIrreducible (Set.range i) := by
    rw [← Set.image_univ]
    exact (IrreducibleSpace.isIrreducible_univ Z).image i i.continuous.continuousOn
  have hYdim : topologicalKrullDim (Set.range i) = ((r + 1 + 1 : ℕ) : WithBot ℕ∞) := by
    rw [topologicalKrullDim_range_eq]; exact hZ
  have hokV : ∀ V : DimIntegralSubscheme P (r + 1), Ok C F V.genericPt := by
    intro V
    haveI := V.2.1
    set x := V.genericPt with hx
    have hclx : closure ({x} : Set X) = (Set.range V.1.subschemeι : Set X) :=
      closure_genericPoint_eq_range V.1.subschemeι
    have hdx : topologicalKrullDim (closure ({x} : Set X)) = ((r + 1 : ℕ) : WithBot ℕ∞) := by
      rw [hclx, topologicalKrullDim_range_eq]; exact V.2.2.2
    by_cases hxC : x ∈ closure ({C.point} : Set X)
    · left
      by_contra hne
      have hsub : closure ({x} : Set X) ⊆ closure ({C.point} : Set X) :=
        closure_minimal (Set.singleton_subset_iff.mpr hxC) isClosed_closure
      have hne' : closure ({x} : Set X) ≠ closure ({C.point} : Set X) := by
        intro h
        apply hne
        have h1 : C.point ∈ closure ({x} : Set X) := by rw [h]; exact subset_closure rfl
        exact ((specializes_iff_mem_closure.2 hxC).antisymm
          (specializes_iff_mem_closure.2 h1)).symm.eq
      have hdC := topologicalKrullDim_closure_curve C
      have hlt := MMP.topologicalKrullDim_lt_of_subset_of_ne isIrreducible_singleton.closure
        isClosed_closure hsub hne' (by rw [hdC]; exact ne_top_nat 1)
      rw [hdx, hdC] at hlt
      have : r + 1 < 1 := by exact_mod_cast hlt
      omega
    · right
      intro j hxj
      have hxP : x ∈ _root_.SheafOfModules.supp P :=
        V.2.2.1 (by rw [← Scheme.IdealSheafData.range_subschemeι]; exact ⟨_, rfl⟩)
      rw [hsuppP] at hxP
      obtain ⟨d, hd⟩ := hxP
      have hdsupp : Dv.subschemeι d ∈ Dv.supportSet := by
        have h0 : Dv.subschemeι d ∈ Set.range Dv.subschemeι := ⟨d, rfl⟩
        rw [Scheme.IdealSheafData.range_subschemeι] at h0
        exact h0
      rw [hsupp] at hdsupp
      have hxnv : x ∉ Stacks.Ample.nonvanishingLocus M σ := by
        have : (Dv.subschemeι ≫ i) d = i (Dv.subschemeι d) := rfl
        rw [← hd, this]; exact hdsupp
      have hxY : x ∈ Set.range i := ⟨Dv.subschemeι d, by rw [← hd]; rfl⟩
      have hmax : ∀ y ∈ Set.range i ∩ F j, y ⤳ x → x = y := by
        rintro y ⟨hyY, hyF⟩ hyx
        by_contra hne
        have hcly : closure ({y} : Set X) ⊆ Set.range i ∩ F j :=
          closure_minimal (Set.singleton_subset_iff.mpr ⟨hyY, hyF⟩) (hYcl.inter (hFc j))
        have hcly' : closure ({y} : Set X) ⊆ Set.range i := hcly.trans Set.inter_subset_left
        have hxcl : closure ({x} : Set X) ⊆ closure ({y} : Set X) :=
          closure_minimal (Set.singleton_subset_iff.mpr (specializes_iff_mem_closure.1 hyx))
            isClosed_closure
        have hne1 : closure ({x} : Set X) ≠ closure ({y} : Set X) := by
          intro h
          apply hne
          have h1 : y ∈ closure ({x} : Set X) := by rw [h]; exact subset_closure rfl
          exact ((specializes_iff_mem_closure.2 (specializes_iff_mem_closure.1 hyx)).antisymm
            (specializes_iff_mem_closure.2 h1)).symm.eq
        have hyY' : closure ({y} : Set X) ≠ Set.range i := by
          intro h
          apply hgenZ j
          have : i (genericPoint Z) ∈ closure ({y} : Set X) := by rw [h]; exact ⟨_, rfl⟩
          exact (hcly this).2
        have hfin : topologicalKrullDim (closure ({y} : Set X)) ≠ ⊤ :=
          ne_top_of_le_ne_top (by rw [hYdim]; exact ne_top_nat _)
            (topologicalKrullDim_le_of_subset hcly')
        have h1 := MMP.topologicalKrullDim_lt_of_subset_of_ne isIrreducible_singleton.closure
          isClosed_closure hxcl hne1 hfin
        have h2 := MMP.topologicalKrullDim_lt_of_subset_of_ne hYirr isClosed_closure hcly' hyY'
          (by rw [hYdim]; exact ne_top_nat _)
        rw [hdx] at h1
        rw [hYdim] at h2
        exact notMem_between (lt_of_lt_of_le' h1 le_rfl) h2
      exact hxnv (hσF x (Set.mem_iUnion.2 ⟨j, ⟨hxY, hxj⟩, hmax⟩) hxC)
  have ih' : ∀ V : DimIntegralSubscheme P (r + 1), ∃ Γ : OneCycle ℤ sX, 0 ≤ Γ ∧
      (C.point ∈ Set.range V.1.subschemeι → 1 ≤ Γ C) ∧
      (∀ D : ProperCurve sX, D ≠ C → Γ D ≠ 0 → ∀ j, D.point ∉ F j) ∧
      ∀ (N : X.Modules) [SheafOfModules.IsInvertible X.presheaf X.ringCatSheaf.2 N],
        intersectionNumber k sX V.1.subschemeι (r + 1) V.topologicalKrullDim_le (fam M N r) =
          OneCycle.degree ℤ sX N Γ := fun V => by
    haveI := V.2.1
    exact ih V.1.subschemeι V.2.2.2 (hokV V)
  choose Γv hΓv0 hΓvC hΓvF hΓveq using ih'
  have hm0 : ∀ x, 0 ≤ Stacks.Chow.sheafMultiplicity P x := fun _ => by
    unfold Stacks.Chow.sheafMultiplicity; positivity
  refine ⟨∑ V, Stacks.Chow.sheafMultiplicity P V.genericPt • Γv V, ?_, ?_, ?_, ?_⟩
  · intro D
    simp only [Finsupp.coe_zero, Pi.zero_apply, Finsupp.coe_finset_sum, Finset.sum_apply,
      Finsupp.coe_smul, Pi.smul_apply, smul_eq_mul]
    exact Finset.sum_nonneg fun V _ =>
      mul_nonneg (hm0 _) (hΓv0 V D)
  · rintro ⟨c, hc⟩
    have hcD : c ∈ Dv.supportSet := by
      rw [hsupp]
      intro h
      exact hσC (hc ▸ h)
    obtain ⟨d0, hd0⟩ : c ∈ Set.range Dv.subschemeι := by
      rw [Scheme.IdealSheafData.range_subschemeι]; exact hcD
    set T : Set Dv.subscheme := irreducibleComponent d0
    have hTmem : T ∈ irreducibleComponents Dv.subscheme :=
      irreducibleComponent_mem_irreducibleComponents d0
    have hTcl : IsClosed T := isClosed_irreducibleComponent
    set ξ : Dv.subscheme := hTmem.1.genericPoint
    have hξT : IsGenericPoint ξ T := by
      have := hTmem.1.isGenericPoint_genericPoint_closure
      rwa [hTcl.closure_eq] at this
    have hξd0 : ξ ⤳ d0 :=
      specializes_iff_mem_closure.mpr (by rw [hξT.def]; exact mem_irreducibleComponent)
    set x : X := (Dv.subschemeι ≫ i) ξ
    have hloc : ringKrullDim (Z.presheaf.stalk (Dv.subschemeι ξ)) = 1 :=
      ringKrullDim_stalk_eq_one_of_isEffectiveCartierDivisor Dv hDv ξ ⟨⟨T, hTmem⟩, hξT⟩
    have htd : td k sX x = ((r + 1 : ℕ) : ℕ∞) := by
      have h := dim_eq_td_add k Z (i ≫ sX) (Dv.subschemeι ξ)
      rw [hZ, hloc, td_comp] at h
      exact td_eq_of_eq_add_one h
    set V0 : X.IdealSheafData := Scheme.IdealSheafData.vanishingIdeal (Closeds.closure {x})
    haveI hV0int : IsIntegral V0.subscheme :=
      Scheme.IdealSheafData.isIntegral_subscheme_vanishingIdeal_closure x
    have hV0dim : topologicalKrullDim V0.subscheme = ((r + 1 : ℕ) : WithBot ℕ∞) := by
      rw [dim_closure_eq_td k sX x, htd]; rfl
    have hV0supp : (V0.support : Set X) ⊆ _root_.SheafOfModules.supp P := by
      rw [Scheme.IdealSheafData.coe_support_vanishingIdeal, hsuppP, Closeds.coe_closure]
      exact closure_minimal (Set.singleton_subset_iff.mpr ⟨ξ, rfl⟩)
        (Dv.subschemeι ≫ i).isClosedEmbedding.isClosed_range
    let V0' : DimIntegralSubscheme P (r + 1) := ⟨V0, hV0int, hV0supp, hV0dim⟩
    have hCV0 : C.point ∈ Set.range V0'.1.subschemeι := by
      rw [Scheme.IdealSheafData.range_subschemeι, Scheme.IdealSheafData.coe_support_vanishingIdeal,
        Closeds.coe_closure, ← specializes_iff_mem_closure, ← hc, ← hd0]
      exact hξd0.map (Dv.subschemeι ≫ i).continuous
    have hΓ1 : 1 ≤ Γv V0' C := hΓvC V0' hCV0
    have hdimsupp : topologicalKrullDim V0.subscheme =
        topologicalKrullDim (_root_.SheafOfModules.supp P) := by
      refine le_antisymm ?_ (hdimP.trans hV0dim.ge)
      rw [← topologicalKrullDim_support_eq]
      exact (Topology.IsEmbedding.inclusion hV0supp).isInducing.topologicalKrullDim_le
    haveI : (Stacks.Ample.unitModule Dv.subscheme).IsCoherent :=
      Stacks.AlgebraicGeometry.CurveEulerBridge.isCoherent_unit k ((Dv.subschemeι ≫ i) ≫ sX)
    haveI : P.IsCoherent :=
      isCoherent_pushforward_of_isClosedImmersion (Dv.subschemeι ≫ i)
        (Stacks.Ample.unitModule Dv.subscheme)
    have hm : 0 < Stacks.Chow.sheafMultiplicity P V0'.genericPt :=
      sheafMultiplicity_genericPt_pos k sX P ⟨V0, hV0int, hV0supp, hdimsupp⟩
    rw [Finsupp.finset_sum_apply]
    calc (1 : ℤ) ≤ (Stacks.Chow.sheafMultiplicity P V0'.genericPt • Γv V0') C := by
          rw [Finsupp.smul_apply, smul_eq_mul]
          nlinarith
      _ ≤ ∑ V, (Stacks.Chow.sheafMultiplicity P V.genericPt • Γv V) C :=
          Finset.single_le_sum (f := fun V => (Stacks.Chow.sheafMultiplicity P V.genericPt •
            Γv V) C) (fun V _ => mul_nonneg
              (hm0 _) (hΓv0 V C))
            (Finset.mem_univ V0')
  · intro D hDC hD j
    rw [Finsupp.finset_sum_apply] at hD
    obtain ⟨V, -, hV⟩ := Finset.exists_ne_zero_of_sum_ne_zero hD
    have : Γv V D ≠ 0 := fun h0 => hV (by simp [h0])
    exact hΓvF V D hDC this j
  · intro N _
    have hL0 : (Scheme.Modules.pullback i).obj (fam M N (r + 1) 0) ≅
        Stacks.Divisors.invertibleSheaf Dv :=
      eqToIso (by simp [fam] <;> rfl) ≪≫ e.symm
    rw [intersectionNumber_eq_of_isEffectiveCartierDivisor' k sX i (r + 1) hZ.le
      (fam M N (r + 1)) Dv hL0]
    have hfam : (fun t : Fin (r + 1) => fam M N (r + 1) t.succ) = fam M N r := by
      funext t
      simp [fam, Fin.val_succ]
    rw [intersectionNumber_congr_family k sX _ (r + 1) _ hfam,
      intersectionNumber_eq_sum_dimComponents, finsum_eq_sum_of_fintype, map_sum]
    refine Finset.sum_congr rfl fun V _ => ?_
    rw [map_zsmul, smul_eq_mul, ← hΓveq V N]

/-! ### All dimensions -/

private theorem good_all {k : Type u} [Field k] [Uncountable k] {X : Scheme.{u}}
    (sX : X ⟶ Spec (.of k)) [IsProper sX] (M : X.Modules)
    [SheafOfModules.IsInvertible X.presheaf X.ringCatSheaf.2 M]
    (C : ProperCurve sX) {ι : Type*} [Countable ι] (F : ι → Set X) (hFc : ∀ j, IsClosed (F j))
    (hsec : ∀ y : X, y ∉ closure ({C.point} : Set X) → ∃ σ : Γ(M, ⊤),
      y ∈ Stacks.Ample.nonvanishingLocus M σ ∧ C.point ∉ Stacks.Ample.nonvanishingLocus M σ)
    (r : ℕ) : ∀ {Z : Scheme} (i : Z ⟶ X) [IsClosedImmersion i] [IsIntegral Z]
      (hZ : topologicalKrullDim Z = ((r + 1 : ℕ) : WithBot ℕ∞)), Good sX M C F r i hZ.le := by
  induction r with
  | zero => exact fun i _ _ hZ => good_base sX M C F i hZ
  | succ r ih =>
    intro Z i _ _ hZ
    haveI : IsLocallyNoetherian X := LocallyOfFiniteType.isLocallyNoetherian sX
    haveI : CompactSpace X := QuasiCompact.compactSpace_of_compactSpace sX
    haveI : IsNoetherian X := ⟨⟩
    have hnc := genericPoint_notMem_closure sX C i r hZ
    set Q : Set X := {i (genericPoint Z)} ∪
      (badPts F (Set.range i) \ closure ({C.point} : Set X)) with hQdef
    have hQ : Q.Countable :=
      (Set.countable_singleton _).union
        ((countable_badPts F hFc i.isClosedEmbedding.isClosed_range).mono Set.diff_subset)
    obtain ⟨σ, hσC, hσQ⟩ := exists_section_avoiding k sX M C.point Q hQ (fun y hy => by
      refine hsec y ?_
      rcases hy with hy | hy
      · rw [Set.mem_singleton_iff.1 hy]; exact hnc
      · exact hy.2)
    exact good_step sX M C F hFc r (fun i _ _ hZ => ih i hZ) i hZ σ
      (hσQ _ (Or.inl rfl)) hσC (fun x hx hxC => hσQ x (Or.inr ⟨hx, hxC⟩))

/-! ### Sections of a multiple of an ample divisor avoiding a curve -/

/-- `𝒪_X(mH) ≅ 𝒪_X(H)^{⊗ m}` for `m ≥ 1`. -/
private theorem nonempty_tensorPowModule_iso {X : Scheme} [IsLocallyNoetherian X]
    [IsNormal X] [CompactSpace X] {H : Divisor X} (hH : H.IsCartier) (m : ℕ) :
    haveI := hH.isInvertibleModule_divisorialSheaf
    Nonempty (Stacks.Ample.tensorPowModule X H.divisorialSheaf ((m + 1 : ℕ) : ℤ) ≅
      ((m + 1) • H).divisorialSheaf) := by
  haveI := hH.isInvertibleModule_divisorialSheaf
  induction m with
  | zero =>
    exact ⟨Stacks.RelativeVeryAmple.tensorPowModuleCongr X _ (by norm_num) ≪≫
      Stacks.Ample.tensorPowModuleOneIso X H.divisorialSheaf ≪≫
        eqToIso (by rw [zero_add, one_nsmul])⟩
  | succ m ih =>
    obtain ⟨e⟩ := ih
    have hm := hH.nsmul (m + 1)
    exact ⟨Stacks.RelativeVeryAmple.tensorPowModuleCongr X _ (by push_cast; ring) ≪≫
      (Stacks.Ample.tensorPowModuleAddIso X H.divisorialSheaf ((m + 1 : ℕ) : ℤ) 1).symm ≪≫
      Stacks.RelativeVeryAmple.tensorModulesMapIso X e
        (Stacks.Ample.tensorPowModuleOneIso X H.divisorialSheaf) ≪≫
      hm.divisorialSheafTensorIso hH ≪≫ eqToIso (by rw [← succ_nsmul])⟩

/-- A power of a section of `L^{⊗ n}` with the same nonvanishing locus, in every degree that
is a positive multiple of `n`. -/
private theorem exists_pow_section {X : Scheme} (L : X.Modules)
    [Stacks.Ample.IsInvertibleModule X L] (n : ℕ)
    (s : Γ(Stacks.Ample.tensorPowModule X L (n : ℤ), ⊤)) (m : ℕ) :
    ∀ q : ℕ, q = n * (m + 1) → ∃ u : Γ(Stacks.Ample.tensorPowModule X L (q : ℤ), ⊤),
      Stacks.AmpleTheory.powNonvanishingOpen X L q u =
        Stacks.AmpleTheory.powNonvanishingOpen X L n s := by
  induction m with
  | zero =>
    intro q hq
    have : q = n := by simpa using hq
    subst this
    exact ⟨s, rfl⟩
  | succ m ih =>
    intro q hq
    obtain ⟨u, hu⟩ := ih (n * (m + 1)) rfl
    obtain ⟨w, hw⟩ :=
      Stacks.SectionExtension.exists_powNonvanishingOpen_eq_inf L n (n * (m + 1)) s u
    have : q = n * (m + 1) + n := by rw [hq]; ring
    subst this
    exact ⟨w, by rw [hw, hu, inf_idem]⟩

private theorem exists_sections {k : Type u} [Field k] {X : Scheme.{u}}
    (sX : X ⟶ Spec (.of k)) [MMP.Mori.IsProjectiveVariety k sX] (H : X.Modules)
    [Stacks.Ample.IsInvertibleModule X H] (hamp : Stacks.Ample.IsAmple X H)
    (C : ProperCurve sX) :
    ∃ p : ℕ, 0 < p ∧
      ∀ y : X, y ∉ closure ({C.point} : Set X) →
        ∃ σ : Γ(Stacks.Ample.tensorPowModule X H (p : ℤ), ⊤),
          y ∈ Stacks.Ample.nonvanishingLocus (Stacks.Ample.tensorPowModule X H (p : ℤ)) σ ∧
            C.point ∉ Stacks.Ample.nonvanishingLocus (Stacks.Ample.tensorPowModule X H (p : ℤ)) σ := by
  classical
  haveI : IsLocallyNoetherian X := LocallyOfFiniteType.isLocallyNoetherian sX
  haveI : CompactSpace X := QuasiCompact.compactSpace_of_compactSpace sX
  haveI : IsNoetherian X := ⟨⟩
  have hb := Stacks.SectionExtension.isBasisNonvanishing_of_isSectionRatio X H
    (Stacks.SectionExtension.isSectionRatio_of_isAmple H hamp) hamp
  let U : X.Opens := ⟨(closure ({C.point} : Set X))ᶜ, isClosed_closure.isOpen_compl⟩
  have hCU : C.point ∉ (U : Set X) := fun h => h (subset_closure rfl)
  choose nf hnf sf hxs hsU using fun y : U => hb y U y.2
  have hcover : (U : Set X) ⊆ ⋃ y : U,
      (Stacks.AmpleTheory.powNonvanishingOpen X H (nf y) (sf y) : Set X) :=
    fun z hz => Set.mem_iUnion.mpr ⟨⟨z, hz⟩, hxs _⟩
  obtain ⟨t, ht⟩ := (TopologicalSpace.NoetherianSpace.isCompact (U : Set X)).elim_finite_subcover
    _ (fun y => (Stacks.AmpleTheory.powNonvanishingOpen X H (nf y) (sf y)).2) hcover
  set P := ∏ y ∈ t, nf y
  have hPpos : 0 < P := Finset.prod_pos fun y _ => hnf y
  refine ⟨P, hPpos, fun z hz => ?_⟩
  obtain ⟨y, hyt, hzy⟩ := Set.mem_iUnion₂.mp (ht hz)
  have hdvd : nf y ∣ P := Finset.dvd_prod_of_mem _ hyt
  obtain ⟨c, hc⟩ := hdvd
  have hc0 : c ≠ 0 := by rintro rfl; simp at hc; omega
  obtain ⟨m, rfl⟩ : ∃ m, c = m + 1 := ⟨c - 1, by omega⟩
  obtain ⟨u, hu⟩ := exists_pow_section H (nf y) (sf y) m P hc
  refine ⟨u, ?_, ?_⟩
  · rw [← Stacks.AmpleTheory.coe_powNonvanishingOpen, hu]
    exact hzy
  · rw [← Stacks.AmpleTheory.coe_powNonvanishingOpen, hu]
    exact fun h => hCU (hsU y h)

/-- A Cartier divisor ample over `Spec k` is ample. -/
private theorem isAmple_of_isRelativelyAmpleCartier' {k : Type u} [Field k] {Z : Scheme.{u}}
    [IsLocallyNoetherian Z] [IsNormal Z] [CompactSpace Z] (sZ : Z ⟶ Spec (.of k))
    [QuasiCompact sZ] {A : Divisor Z} (hA : MMP.Flips.IsRelativelyAmpleCartier sZ A) :
    haveI := hA.1.isInvertibleModule_divisorialSheaf
    Stacks.Ample.IsAmple Z A.divisorialSheaf := by
  haveI := hA.1.isInvertibleModule_divisorialSheaf
  refine (Stacks.RelativeAmpleAffineBase.isRelativelyAmple_iff_isAmple sZ _).mp
      (Stacks.RelativeAmpleLocalOnBase.isRelativelyAmple_of_forall_exists_isAmple sZ _
        inferInstance ?_)
  intro y
  obtain ⟨V, hV, hyV, -⟩ := exists_isAffineOpen_mem_and_subset (U := ⊤) (Set.mem_univ y)
  exact ⟨V, hV, hyV, hA.2 V hV⟩

/-- **The cycle through a curve, for invertible sheaves.** -/
private theorem exists_oneCycle_sheaf (k : Type u) [Field k] [Uncountable k] {X : Scheme.{u}}
    (sX : X ⟶ Spec (.of k)) [IsProjectiveVariety k sX]
    (n : ℕ) (hdim : topologicalKrullDim X = (n + 2 : ℕ)) (H : X.Modules)
    [SheafOfModules.IsInvertible X.presheaf X.ringCatSheaf.2 H] (hamp : Stacks.Ample.IsAmple X H)
    (C : ProperCurve sX) {ι : Type*} [Countable ι] (F : ι → Set X) (hFc : ∀ j, IsClosed (F j))
    (hF : ∀ j, F j ≠ Set.univ) :
    ∃ p : ℕ, 0 < p ∧ ∃ Γ : OneCycle ℤ sX, 0 ≤ Γ ∧ 1 ≤ Γ C ∧
      (∀ D : ProperCurve sX, D ≠ C → Γ D ≠ 0 → ∀ j, D.point ∉ F j) ∧
      ∀ (N : X.Modules) [SheafOfModules.IsInvertible X.presheaf X.ringCatSheaf.2 N],
        intersectionNumber k sX (𝟙 X) (n + 2) hdim.le
            (Fin.cons N fun _ => Stacks.Ample.tensorPowModule X H (p : ℤ)) =
          OneCycle.degree ℤ sX N Γ := by
  classical
  haveI : IsIntegral X := AlgebraicGeometry.IsVariety.toIsIntegral (k := k) (f := sX)
  obtain ⟨p, hp, hsec⟩ := exists_sections sX H hamp C
  have hok : Ok C F ((𝟙 X : X ⟶ X) (genericPoint X)) := by
    right
    intro j hj
    apply hF j
    rw [← (hFc j).closure_eq, Set.eq_univ_iff_forall]
    intro y
    have : y ∈ closure ({genericPoint X} : Set X) := by
      rw [(genericPoint_spec X).def]; trivial
    exact closure_mono (Set.singleton_subset_iff.mpr hj) this
  obtain ⟨Γ, hΓ, hC, hF', hN⟩ :=
    good_all sX (Stacks.Ample.tensorPowModule X H (p : ℤ)) C F hFc hsec (n + 1) (𝟙 X) hdim hok
  refine ⟨p, hp, Γ, hΓ, hC ⟨C.point, rfl⟩, hF', fun N _ => ?_⟩
  rw [← intersectionNumber_comp_perm k sX (𝟙 X) (n + 2) hdim.le _ (finRotate (n + 2))]
  have hfam : (fun j => (Fin.cons N fun _ => Stacks.Ample.tensorPowModule X H (p : ℤ) :
      Fin (n + 2) → X.Modules) (finRotate (n + 2) j)) =
      fam (Stacks.Ample.tensorPowModule X H (p : ℤ)) N (n + 1) := by
    funext j
    induction j using Fin.lastCases with
    | last => simp [fam, finRotate_last]
    | cast t =>
      have ht : (t : ℕ) ≠ n + 1 := by omega
      rw [finRotate_apply, Fin.coeSucc_eq_succ]
      simp [fam, ht]
  rw [intersectionNumber_congr_family k sX (𝟙 X) (n + 2) hdim.le hfam, hN]

end MMP.Mori

namespace MMP.Mori.Divisor

attribute [local instance] isInvertible_finCons

/-- The degree of an invertible sheaf `𝒪_X(N)` along a curve is the one-fold intersection number
of the Cartier divisor `N` on the curve. -/
private theorem degree_eq_intersectionNumberOn {k : Type u} [Field k] {X : Scheme.{u}}
    {sX : X ⟶ Spec (.of k)} [IsProper sX] [IsLocallyNoetherian X] [IsNormal X]
    [CompactSpace X] (D : ProperCurve sX) {N : Divisor X} (hN : N.IsCartier) :
    haveI := hN.isInvertibleModule_divisorialSheaf
    ProperCurve.degree k D N.divisorialSheaf =
      intersectionNumberOn k sX D.ι 1 D.dim_le (fun _ => N) (fun _ => hN) := by
  haveI := hN.isInvertibleModule_divisorialSheaf
  have h1 := MMP.Mori.Snapper.sheafIntersectionNumber_eq_intersectionNumber k sX D.ι 1 D.dim_le
    (fun _ => N.divisorialSheaf)
  have h2 := intersectionNumber_one_eq_invertibleCurveDegree k sX D.ι D.dim_le N.divisorialSheaf
  exact (h1.trans h2).symm

/-- **An ample complete-intersection cycle through a curve, with very general residual curves.**
Let `X` be a normal projective variety of dimension `n + 2` over an uncountable field `k`, `H` an
ample Cartier divisor, `C ⊆ X` a curve and `(F i)` a countable family of proper closed subsets of
`X`. Then there are `p ≥ 1`, `e ≥ 1` and an effective integral `1`-cycle `Z`, none of whose
components is `C` or lies in some `F i`, such that `(N · (pH)^{n+1}) = e (N · C) + (N · Z)` for
every Cartier divisor `N` on `X`. -/
@[mmp "lem_nud_cycle_through_curve"]
public theorem exists_oneCycle_intersectionNumberOn_nsmul_eq_of_forall_notMem (k : Type u)
    [Field k] [Uncountable k] {X : Scheme.{u}} (sX : X ⟶ Spec (.of k))
    [IsProjectiveVariety k sX] [IsNormal X] [IsLocallyNoetherian X] [CompactSpace X] (n : ℕ)
    (hdim : topologicalKrullDim X = (n + 2 : ℕ)) {H : Divisor X}
    (hH : MMP.Flips.IsRelativelyAmpleCartier sX H) (C : ProperCurve sX)
    {ι : Type v} [Countable ι] (F : ι → Set X) (hFc : ∀ i, IsClosed (F i))
    (hF : ∀ i, F i ≠ Set.univ) :
    ∃ p : ℕ, 0 < p ∧ ∃ e : ℕ, 0 < e ∧ ∃ Z : OneCycle ℤ sX, 0 ≤ Z ∧
      (∀ D ∈ Z.support, D ≠ C ∧ ∀ i, D.point ∉ F i) ∧
      ∀ (N : Divisor X) (hN : N.IsCartier),
        intersectionNumberOn k sX (𝟙 X) (n + 2) hdim.le (Fin.cons N fun _ => p • H)
            (Fin.cases hN fun _ => hH.1.nsmul p) =
          e * intersectionNumberOn k sX C.ι 1 C.dim_le (fun _ => N) (fun _ => hN) +
            Z.sum fun D z => z * intersectionNumberOn k sX D.ι 1 D.dim_le (fun _ => N)
              (fun _ => hN) := by
  classical
  haveI := hH.1.isInvertibleModule_divisorialSheaf
  have hamp : Stacks.Ample.IsAmple X H.divisorialSheaf := isAmple_of_isRelativelyAmpleCartier' sX hH
  obtain ⟨p, hp, Γ, hΓ, hC, hF', hN⟩ :=
    exists_oneCycle_sheaf k sX n hdim H.divisorialSheaf hamp C F hFc hF
  obtain ⟨m, rfl⟩ : ∃ m, p = m + 1 := ⟨p - 1, by omega⟩
  obtain ⟨e'⟩ := nonempty_tensorPowModule_iso hH.1 m
  have hC' : 0 ≤ Γ C := by linarith
  refine ⟨m + 1, hp, (Γ C).toNat, by omega, Γ - Finsupp.single C (Γ C), ?_, ?_, fun N hN' => ?_⟩
  · intro D
    by_cases h : D = C
    · subst h; simp
    · simpa [Finsupp.single_apply, Ne.symm h] using hΓ D
  · intro D hD
    have hDC : D ≠ C := by
      rintro rfl
      simp at hD
    refine ⟨hDC, hF' D hDC ?_⟩
    intro h0
    apply (Finsupp.mem_support_iff.1 hD)
    simp [Finsupp.single_apply, Ne.symm hDC, h0]
  · haveI := hN'.isInvertibleModule_divisorialSheaf
    have hB : ∀ j : Fin (n + 2),
        ((Fin.cons N fun _ => (m + 1) • H : Fin (n + 2) → Divisor X) j).IsCartier :=
      Fin.cases hN' fun _ => hH.1.nsmul (m + 1)
    haveI := fun j => (hB j).isInvertibleModule_divisorialSheaf
    have h1 : intersectionNumberOn k sX (𝟙 X) (n + 2) hdim.le
        (Fin.cons N fun _ => (m + 1) • H) (Fin.cases hN' fun _ => hH.1.nsmul (m + 1)) =
          intersectionNumber k sX (𝟙 X) (n + 2) hdim.le
            (fun j => ((Fin.cons N fun _ => (m + 1) • H :
              Fin (n + 2) → Divisor X) j).divisorialSheaf) :=
      MMP.Mori.Snapper.sheafIntersectionNumber_eq_intersectionNumber k sX (𝟙 X) (n + 2) hdim.le _
    have h2 : intersectionNumber k sX (𝟙 X) (n + 2) hdim.le
            (fun j => ((Fin.cons N fun _ => (m + 1) • H :
              Fin (n + 2) → Divisor X) j).divisorialSheaf) =
          OneCycle.degree ℤ sX N.divisorialSheaf Γ := by
      rw [intersectionNumber_eq_of_forall_iso k sX (𝟙 X) (n + 2) hdim.le _
        (Fin.cons N.divisorialSheaf fun _ =>
          Stacks.Ample.tensorPowModule X H.divisorialSheaf ((m + 1 : ℕ) : ℤ))
        (fun j => by
          refine Fin.cases ?_ (fun t => ?_) j
          · exact ⟨Iso.refl _⟩
          · exact ⟨e'.symm⟩)]
      exact hN N.divisorialSheaf
    rw [h1, h2]
    conv_lhs => rw [show Γ = Finsupp.single C (Γ C) + (Γ - Finsupp.single C (Γ C)) by abel]
    rw [map_add, OneCycle.degree_apply ℤ sX N.divisorialSheaf (Finsupp.single C (Γ C)),
      Finsupp.sum_single_index (zero_mul _), Int.cast_id, OneCycle.degree_apply]
    rw [Int.toNat_of_nonneg hC']
    simp only [degree_eq_intersectionNumberOn _ hN', Int.cast_id]

end MMP.Mori.Divisor
