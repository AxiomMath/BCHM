module
public import MMP.Formalized.def_bcv_rational_affine_subspace_euclidean
public import Mathlib.Analysis.RCLike.Basic
public import Mathlib.Data.Matrix.ColumnRowPartitioned
public import Mathlib.NumberTheory.NumberField.Basic
public import Mathlib.RingTheory.Etale.Weakly
public import Mathlib.RingTheory.Flat.TorsionFree
public import Mathlib.RingTheory.SimpleRing.Principal
public import Mathlib.RingTheory.TotallySplit

/-!
# Intersections of rational affine subspaces

A nonempty intersection `V₁ ∩ V₂` of two rational affine subspaces `V₁` and `V₂` of `ι → ℝ` is
a rational affine subspace. Writing `V₁ = {d₀ + ∑ tᵢ dᵢ}` and `V₂ = {e₀ + ∑ sⱼ eⱼ}`, the set
`V₁ ∩ V₂` is the image of the real solution set of the rational linear system
`d₀ + ∑ tᵢ dᵢ = e₀ + ∑ sⱼ eⱼ` in the unknowns `(t, s)`. This solution set is nonempty, so it
contains a rational point and its direction is spanned by rational vectors; the same then holds for
`V₁ ∩ V₂`.

## Main results

* `IsRationalAffineSubspace.inter`: a nonempty intersection of two rational affine subspaces is
  a rational affine subspace.

## Implementation notes

The ambient space is `ι → ℝ` for an arbitrary index type `ι`, as in `IsRationalAffineSubspace`;
the space `ℝ^r` of [BCHM] is the case `ι = Fin r`. For infinite `ι` the linear system
`d₀ + ∑ tᵢ dᵢ = e₀ + ∑ sⱼ eⱼ` has infinitely many rational equations, but its rows lie in a
finite-dimensional `ℚ`-vector space, so finitely many of them cut out the same solution set.

## References

* [C. Birkar, P. Cascini, C. Hacon, J. McKernan, *Existence of minimal models for varieties of
  log general type*][BCHM], §3.7
-/

namespace MMP.BCHM

open Matrix

variable {ι : Type*}

/-- A real vector `c` in the kernel of a rational matrix `A` is a finite real combination of
rational vectors in the kernel of `A`. -/
private lemma exists_rat_family {σ κ : Type*} [Fintype σ] (A : Matrix κ σ ℚ) (c : σ → ℝ)
    (hc : (A.map ((↑) : ℚ → ℝ)) *ᵥ c = 0) :
    ∃ (m : ℕ) (q : Fin m → σ → ℚ) (b : Fin m → ℝ), (∀ l, A *ᵥ q l = 0) ∧
      ∀ s, c s = ∑ l, b l * (q l s : ℝ) := by
  classical
  let M : Submodule ℚ ℝ := Submodule.span ℚ (Set.range c)
  haveI : FiniteDimensional ℚ M := FiniteDimensional.span_of_finite ℚ (Set.finite_range c)
  let bs := Module.finBasis ℚ M
  let cM : σ → M := fun s => ⟨c s, Submodule.subset_span ⟨s, rfl⟩⟩
  have hcs : ∀ s, c s = ∑ l, ((bs.repr (cM s) l : ℚ) : ℝ) * (bs l : ℝ) := by
    intro s
    have := congrArg Subtype.val (bs.sum_repr (cM s))
    simp only [Submodule.coe_sum, Submodule.coe_smul, Rat.smul_def] at this
    push_cast at this
    exact this.symm
  refine ⟨_, fun l s => bs.repr (cM s) l, fun l => (bs l : ℝ), ?_, ?_⟩
  · intro l
    funext k
    have h1 : ∑ l, (∑ s, A k s * bs.repr (cM s) l) • bs l = 0 := by
      apply Subtype.ext
      have := congrFun hc k
      simp only [Matrix.mulVec, dotProduct, Matrix.map_apply, Pi.zero_apply] at this
      simp only [Submodule.coe_sum, Submodule.coe_smul, Rat.smul_def]
      push_cast
      simp only [hcs, Finset.mul_sum] at this
      rw [Finset.sum_comm] at this
      rw [← this]
      refine Finset.sum_congr rfl fun l _ => ?_
      rw [Finset.sum_mul]
      refine Finset.sum_congr rfl fun s _ => ?_
      ring
    have h2 := Fintype.linearIndependent_iff.1 bs.linearIndependent _ h1 l
    simpa [Matrix.mulVec, dotProduct] using h2
  · intro s
    rw [hcs]
    refine Finset.sum_congr rfl fun l _ => ?_
    ring

/-- The real kernel of a rational matrix `A` is spanned over `ℝ` by finitely many rational vectors
in the kernel of `A`. -/
private lemma exists_finite_rat_basis {σ κ : Type*} [Fintype σ] (A : Matrix κ σ ℚ) :
    ∃ (r : ℕ) (β : Fin r → σ → ℚ), (∀ i, A *ᵥ β i = 0) ∧
      ∀ c : σ → ℝ, (A.map ((↑) : ℚ → ℝ)) *ᵥ c = 0 →
        ∃ t : Fin r → ℝ, ∀ s, c s = ∑ i, t i * (β i s : ℝ) := by
  classical
  let S : Submodule ℚ (σ → ℚ) := LinearMap.ker (Matrix.mulVecLin A)
  let bS := Module.finBasis ℚ S
  refine ⟨_, fun i => (bS i : σ → ℚ), fun i => (bS i).2, ?_⟩
  intro c hc
  obtain ⟨m, q, b, hq, hcq⟩ := exists_rat_family A c hc
  have hq' : ∀ l, q l ∈ S := fun l => LinearMap.mem_ker.2 (by simpa using hq l)
  refine ⟨fun i => ∑ l, b l * (bS.repr ⟨q l, hq' l⟩ i : ℚ), fun s => ?_⟩
  have hqs : ∀ l s, (q l s : ℝ) =
      ∑ i, ((bS.repr ⟨q l, hq' l⟩ i : ℚ) : ℝ) * (((bS i : S) : σ → ℚ) s : ℝ) := by
    intro l s
    have := congrArg (fun x : S => ((x : σ → ℚ) s : ℝ)) (bS.sum_repr ⟨q l, hq' l⟩)
    simp only [Submodule.coe_sum, Submodule.coe_smul, Finset.sum_apply, Pi.smul_apply,
      smul_eq_mul] at this
    push_cast at this
    exact this.symm
  rw [hcq]
  simp only [hqs, Finset.mul_sum, Finset.sum_mul]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun l _ => ?_
  ring

private lemma cast_mulVec_eq_zero {σ κ : Type*} [Fintype σ] (A : Matrix κ σ ℚ) (q : σ → ℚ)
    (h : A *ᵥ q = 0) : (A.map ((↑) : ℚ → ℝ)) *ᵥ (fun s => (q s : ℝ)) = 0 := by
  funext k
  have := RingHom.map_mulVec (Rat.castHom ℝ) A q k
  rw [h] at this
  have h3 : ((A.map (Rat.castHom ℝ)) *ᵥ ((Rat.castHom ℝ) ∘ q)) k = 0 := by
    rw [← this]
    simp
  exact h3

private lemma eval_affine {p : ℕ} (d₀ : ι → ℚ) (d : Fin p → ι → ℚ) (t : Fin p → ℝ) (k : ι) :
    ((fun j => (d₀ j : ℝ)) + ∑ i, t i • fun j => (d i j : ℝ)) k
      = (d₀ k : ℝ) + ∑ i, t i * (d i k : ℝ) := by
  simp [Finset.sum_apply]

private def interMat {p q : ℕ} (d₀ e₀ : ι → ℚ) (d : Fin p → ι → ℚ) (e : Fin q → ι → ℚ) :
    Matrix ι (Fin p ⊕ Fin q ⊕ Unit) ℚ :=
  Matrix.of fun k σ =>
    Sum.elim (fun i => d i k) (Sum.elim (fun j => - e j k) (fun _ => d₀ k - e₀ k)) σ

private def interMatAug {p q : ℕ} (d₀ e₀ : ι → ℚ) (d : Fin p → ι → ℚ) (e : Fin q → ι → ℚ) :
    Matrix (ι ⊕ Unit) (Fin p ⊕ Fin q ⊕ Unit) ℚ :=
  Matrix.fromRows (interMat d₀ e₀ d e) (Matrix.of fun _ σ => Sum.elim (fun _ => 0)
    (Sum.elim (fun _ => 0) (fun _ => 1)) σ)

private lemma mulVec_interMat {p q : ℕ} {d₀ e₀ : ι → ℚ} {d : Fin p → ι → ℚ}
    {e : Fin q → ι → ℚ} (c : Fin p ⊕ Fin q ⊕ Unit → ℝ) (k : ι) :
    (((interMat d₀ e₀ d e).map ((↑) : ℚ → ℝ)) *ᵥ c) k =
      ∑ i, (d i k : ℝ) * c (Sum.inl i) - ∑ j, (e j k : ℝ) * c (Sum.inr (Sum.inl j))
        + ((d₀ k : ℝ) - e₀ k) * c (Sum.inr (Sum.inr ())) := by
  simp [Matrix.mulVec, dotProduct, Fintype.sum_sum_type, interMat, sub_eq_add_neg,
    Finset.sum_neg_distrib]
  ring

private lemma mulVec_interMatAug_inl {p q : ℕ} {d₀ e₀ : ι → ℚ} {d : Fin p → ι → ℚ}
    {e : Fin q → ι → ℚ} (c : Fin p ⊕ Fin q ⊕ Unit → ℝ) (k : ι) :
    (((interMatAug d₀ e₀ d e).map ((↑) : ℚ → ℝ)) *ᵥ c) (Sum.inl k) =
      (((interMat d₀ e₀ d e).map ((↑) : ℚ → ℝ)) *ᵥ c) k := by
  simp [interMatAug, Matrix.mulVec, dotProduct, Matrix.fromRows_apply_inl]

private lemma mulVec_interMatAug_inr {p q : ℕ} {d₀ e₀ : ι → ℚ} {d : Fin p → ι → ℚ}
    {e : Fin q → ι → ℚ} (c : Fin p ⊕ Fin q ⊕ Unit → ℝ) :
    (((interMatAug d₀ e₀ d e).map ((↑) : ℚ → ℝ)) *ᵥ c) (Sum.inr ()) =
      c (Sum.inr (Sum.inr ())) := by
  simp [interMatAug, Matrix.fromRows_mulVec, Matrix.mulVec, dotProduct, Fintype.sum_sum_type]

private lemma mulVec_interMat_eq_zero {p q : ℕ} (d₀ e₀ : ι → ℚ) (d : Fin p → ι → ℚ)
    (e : Fin q → ι → ℚ) (t : Fin p → ℝ) (s : Fin q → ℝ) (x : ι → ℝ)
    (ht : (fun j => (d₀ j : ℝ)) + ∑ i, t i • (fun j => (d i j : ℝ)) = x)
    (hs : (fun j => (e₀ j : ℝ)) + ∑ i, s i • (fun j => (e i j : ℝ)) = x) :
    ((interMat d₀ e₀ d e).map ((↑) : ℚ → ℝ)) *ᵥ
      (Sum.elim t (Sum.elim s (fun _ => (1 : ℝ)))) = 0 := by
  funext k
  rw [mulVec_interMat]
  have h1 := eval_affine d₀ d t k
  have h2 := eval_affine e₀ e s k
  rw [ht] at h1
  rw [hs] at h2
  have e1 : ∑ i, (d i k : ℝ) * t i = ∑ i, t i * d i k :=
    Finset.sum_congr rfl fun _ _ => mul_comm _ _
  have e2 : ∑ j, (e j k : ℝ) * s j = ∑ j, s j * e j k :=
    Finset.sum_congr rfl fun _ _ => mul_comm _ _
  simp only [Sum.elim_inl, Sum.elim_inr, Pi.zero_apply]
  linarith

private lemma sum_mul_cast_expand {p r : ℕ} {τ : Type*} (d : Fin p → ι → ℚ)
    (c0 : Fin p ⊕ τ → ℚ) (β : Fin r → Fin p ⊕ τ → ℚ) (c : Fin p → ℝ) (t' : Fin r → ℝ)
    (hc : ∀ i, c i = (c0 (Sum.inl i) : ℝ) + ∑ l, t' l * (β l (Sum.inl i) : ℝ)) (k : ι) :
    ∑ i, c i * (d i k : ℝ) = ((∑ i, c0 (Sum.inl i) * d i k : ℚ) : ℝ)
      + ∑ l, t' l * ((∑ i, β l (Sum.inl i) * d i k : ℚ) : ℝ) := by
  push_cast
  simp only [hc, add_mul, Finset.sum_add_distrib, Finset.sum_mul, Finset.mul_sum]
  congr 1
  rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun l _ => Finset.sum_congr rfl fun i _ => by ring

private lemma exists_rat_param {p q : ℕ} (d₀ e₀ : ι → ℚ) (d : Fin p → ι → ℚ)
    (e : Fin q → ι → ℚ) (t : Fin p → ℝ) (s : Fin q → ℝ) (x : ι → ℝ)
    (ht : (fun j => (d₀ j : ℝ)) + ∑ i, t i • (fun j => (d i j : ℝ)) = x)
    (hs : (fun j => (e₀ j : ℝ)) + ∑ i, s i • (fun j => (e i j : ℝ)) = x) :
    ∃ (r : ℕ) (c0 : Fin p ⊕ Fin q ⊕ Unit → ℚ) (β : Fin r → Fin p ⊕ Fin q ⊕ Unit → ℚ),
      ((interMat d₀ e₀ d e).map ((↑) : ℚ → ℝ)) *ᵥ (fun σ => (c0 σ : ℝ)) = 0 ∧
      c0 (Sum.inr (Sum.inr ())) = 1 ∧
      (∀ l, β l (Sum.inr (Sum.inr ())) = 0) ∧
      (∀ l k, (((interMat d₀ e₀ d e).map ((↑) : ℚ → ℝ)) *ᵥ (fun σ => (β l σ : ℝ))) k = 0) ∧
      ∀ c : Fin p ⊕ Fin q ⊕ Unit → ℝ,
        ((interMatAug d₀ e₀ d e).map ((↑) : ℚ → ℝ)) *ᵥ c = 0 →
          ∃ t' : Fin r → ℝ, ∀ σ, c σ = ∑ l, t' l * (β l σ : ℝ) := by
  obtain ⟨r₁, β₁, hβ₁, hspan₁⟩ := exists_finite_rat_basis (interMat d₀ e₀ d e)
  obtain ⟨t₁, ht₁⟩ := hspan₁ _ (mulVec_interMat_eq_zero d₀ e₀ d e t s x ht hs)
  have hu := ht₁ (Sum.inr (Sum.inr ()))
  simp only [Sum.elim_inr] at hu
  obtain ⟨i₀, hi₀⟩ : ∃ i, β₁ i (Sum.inr (Sum.inr ())) ≠ 0 := by
    by_contra h
    push Not at h
    simp [h] at hu
  set c0 : Fin p ⊕ Fin q ⊕ Unit → ℚ := (β₁ i₀ (Sum.inr (Sum.inr ())))⁻¹ • β₁ i₀ with hc0
  have hc0A : interMat d₀ e₀ d e *ᵥ c0 = 0 := by rw [hc0, Matrix.mulVec_smul, hβ₁, smul_zero]
  have hc0u : c0 (Sum.inr (Sum.inr ())) = 1 := by simp [hc0, hi₀]
  obtain ⟨r, β, hβ, hspan⟩ := exists_finite_rat_basis (interMatAug d₀ e₀ d e)
  refine ⟨r, c0, β, cast_mulVec_eq_zero _ c0 hc0A, hc0u, fun l => ?_, fun l k => ?_, hspan⟩
  · have := congrFun (cast_mulVec_eq_zero _ (β l) (hβ l)) (Sum.inr ())
    rw [mulVec_interMatAug_inr] at this
    simpa using this
  · have := congrFun (cast_mulVec_eq_zero _ (β l) (hβ l)) (Sum.inl k)
    rw [mulVec_interMatAug_inl] at this
    simpa using this

private lemma exists_param_of_mem_inter {p q r : ℕ} (d₀ e₀ : ι → ℚ) (d : Fin p → ι → ℚ)
    (e : Fin q → ι → ℚ) (c0 : Fin p ⊕ Fin q ⊕ Unit → ℚ)
    (β : Fin r → Fin p ⊕ Fin q ⊕ Unit → ℚ)
    (hc0R : ((interMat d₀ e₀ d e).map ((↑) : ℚ → ℝ)) *ᵥ (fun σ => (c0 σ : ℝ)) = 0)
    (hc0u : c0 (Sum.inr (Sum.inr ())) = 1)
    (hspan : ∀ c : Fin p ⊕ Fin q ⊕ Unit → ℝ,
      ((interMatAug d₀ e₀ d e).map ((↑) : ℚ → ℝ)) *ᵥ c = 0 →
        ∃ t' : Fin r → ℝ, ∀ σ, c σ = ∑ l, t' l * (β l σ : ℝ))
    (t : Fin p → ℝ) (s : Fin q → ℝ) (x' : ι → ℝ)
    (ht : (fun j => (d₀ j : ℝ)) + ∑ i, t i • (fun j => (d i j : ℝ)) = x')
    (hs : (fun j => (e₀ j : ℝ)) + ∑ i, s i • (fun j => (e i j : ℝ)) = x') :
    ∃ y : Fin r → ℝ, (fun j => ((d₀ j + ∑ i, c0 (Sum.inl i) * d i j : ℚ) : ℝ)) +
      ∑ l, y l • (fun j => ((∑ i, β l (Sum.inl i) * d i j : ℚ) : ℝ)) = x' := by
  have hc := mulVec_interMat_eq_zero d₀ e₀ d e t s x' ht hs
  have hd : ((interMatAug d₀ e₀ d e).map ((↑) : ℚ → ℝ)) *ᵥ
      (Sum.elim t (Sum.elim s (fun _ => (1 : ℝ))) - fun σ => (c0 σ : ℝ)) = 0 := by
    funext k
    rcases k with k | ⟨⟩
    · rw [Matrix.mulVec_sub, Pi.sub_apply, mulVec_interMatAug_inl, mulVec_interMatAug_inl, hc,
        hc0R]
      simp
    · rw [Matrix.mulVec_sub, Pi.sub_apply, mulVec_interMatAug_inr, mulVec_interMatAug_inr]
      simp [hc0u]
  obtain ⟨t', ht'⟩ := hspan _ hd
  refine ⟨t', ?_⟩
  funext k
  beta_reduce
  rw [eval_affine]
  have h1 := eval_affine d₀ d t k
  rw [ht] at h1
  have hti : ∀ i, t i = (c0 (Sum.inl i) : ℝ) + ∑ l, t' l * (β l (Sum.inl i) : ℝ) := by
    intro i
    have := ht' (Sum.inl i)
    simp only [Pi.sub_apply, Sum.elim_inl] at this
    linarith
  rw [h1, sum_mul_cast_expand d c0 β t t' hti k]
  push_cast
  ring

private lemma mem_inter_of_exists_param {p q r : ℕ} (d₀ e₀ : ι → ℚ) (d : Fin p → ι → ℚ)
    (e : Fin q → ι → ℚ) (c0 : Fin p ⊕ Fin q ⊕ Unit → ℚ)
    (β : Fin r → Fin p ⊕ Fin q ⊕ Unit → ℚ)
    (hc0R : ((interMat d₀ e₀ d e).map ((↑) : ℚ → ℝ)) *ᵥ (fun σ => (c0 σ : ℝ)) = 0)
    (hc0u : c0 (Sum.inr (Sum.inr ())) = 1)
    (hβu : ∀ l, β l (Sum.inr (Sum.inr ())) = 0)
    (hβA : ∀ l k,
      (((interMat d₀ e₀ d e).map ((↑) : ℚ → ℝ)) *ᵥ (fun σ => (β l σ : ℝ))) k = 0)
    (x' : ι → ℝ)
    (h : ∃ y : Fin r → ℝ, (fun j => ((d₀ j + ∑ i, c0 (Sum.inl i) * d i j : ℚ) : ℝ)) +
      ∑ l, y l • (fun j => ((∑ i, β l (Sum.inl i) * d i j : ℚ) : ℝ)) = x') :
    (∃ y : Fin p → ℝ, (fun j => (d₀ j : ℝ)) + ∑ i, y i • (fun j => (d i j : ℝ)) = x') ∧
      ∃ y : Fin q → ℝ, (fun j => (e₀ j : ℝ)) + ∑ i, y i • (fun j => (e i j : ℝ)) = x' := by
  obtain ⟨t', ht'⟩ := h
  set c' : Fin p ⊕ Fin q ⊕ Unit → ℝ :=
    (fun σ => (c0 σ : ℝ)) + ∑ l, t' l • (fun σ => (β l σ : ℝ)) with hc'
  have hc'val : ∀ σ, c' σ = (c0 σ : ℝ) + ∑ l, t' l * (β l σ : ℝ) := by
    intro σ
    simp [hc', Finset.sum_apply]
  have hc'u : c' (Sum.inr (Sum.inr ())) = 1 := by
    rw [hc'val]
    simp [hβu, hc0u]
  have hc'A : ((interMat d₀ e₀ d e).map ((↑) : ℚ → ℝ)) *ᵥ c' = 0 := by
    rw [hc', Matrix.mulVec_add, Matrix.mulVec_sum, hc0R]
    funext k
    simp [Finset.sum_apply, Matrix.mulVec_smul, hβA]
  have hxk : ∀ k, x' k = (d₀ k : ℝ) + ∑ i, c' (Sum.inl i) * d i k := by
    intro k
    rw [← ht']
    beta_reduce
    rw [eval_affine, sum_mul_cast_expand d c0 β (fun i => c' (Sum.inl i)) t'
      (fun i => hc'val _) k]
    push_cast
    ring
  refine ⟨⟨fun i => c' (Sum.inl i), ?_⟩, ⟨fun j => c' (Sum.inr (Sum.inl j)), ?_⟩⟩
  · funext k
    beta_reduce
    rw [eval_affine, hxk]
  · funext k
    beta_reduce
    rw [eval_affine, hxk]
    have h0 := congrFun hc'A k
    rw [mulVec_interMat, hc'u] at h0
    have e1 : ∑ i, (d i k : ℝ) * c' (Sum.inl i) = ∑ i, c' (Sum.inl i) * d i k :=
      Finset.sum_congr rfl fun _ _ => mul_comm _ _
    have e2 : ∑ j, (e j k : ℝ) * c' (Sum.inr (Sum.inl j))
        = ∑ j, c' (Sum.inr (Sum.inl j)) * e j k :=
      Finset.sum_congr rfl fun _ _ => mul_comm _ _
    simp only [Pi.zero_apply] at h0
    linarith

/-- A nonempty intersection of two rational affine subspaces of `ι → ℝ` is a rational affine
subspace. -/
@[mmp "lem_bcv_rational_affine_intersection"]
public theorem IsRationalAffineSubspace.inter {V₁ V₂ : Set (ι → ℝ)}
    (h₁ : IsRationalAffineSubspace V₁) (h₂ : IsRationalAffineSubspace V₂)
    (hne : (V₁ ∩ V₂).Nonempty) : IsRationalAffineSubspace (V₁ ∩ V₂) := by
  obtain ⟨p, d₀, d, rfl⟩ := h₁
  obtain ⟨q, e₀, e, rfl⟩ := h₂
  obtain ⟨x, ⟨t, ht⟩, ⟨s, hs⟩⟩ := hne
  obtain ⟨r, c0, β, hc0R, hc0u, hβu, hβA, hspan⟩ := exists_rat_param d₀ e₀ d e t s x ht hs
  refine ⟨r, fun k => d₀ k + ∑ i, c0 (Sum.inl i) * d i k,
    fun l k => ∑ i, β l (Sum.inl i) * d i k, ?_⟩
  ext x'
  simp only [Set.mem_inter_iff, Set.mem_range]
  exact ⟨fun ⟨⟨t, ht⟩, ⟨s, hs⟩⟩ =>
    exists_param_of_mem_inter d₀ e₀ d e c0 β hc0R hc0u hspan t s x' ht hs,
    mem_inter_of_exists_param d₀ e₀ d e c0 β hc0R hc0u hβu hβA x'⟩

end MMP.BCHM
