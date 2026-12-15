module
public import MMP.Formalized.def_bcv_rational_polyhedron_euclidean

/-!
# Images of rational polyhedra under rational affine maps

The image of a rational polyhedron `P ⊆ ℝ^r` under an affine map `x ↦ M x + c`, where `M` is
an `s × r` matrix with rational entries and `c ∈ ℚ^s`, is a rational polyhedron in `ℝ^s`. The
image is the projection to the `y`-coordinates of the rational polyhedron
`{(x, y) | x ∈ P, y = M x + c} ⊆ ℝ^r × ℝ^s`, and Fourier–Motzkin elimination of the coordinates
of `x`, one at a time, preserves rationality of the defining inequalities.

## Main results

* `IsRationalPolyhedron.image_mulVec_add`: the image of a rational polyhedron under a rational
  affine map is a rational polyhedron.

## Implementation notes

The rational matrix `M` and vector `c` act on `ℝ^r = Fin r → ℝ` through their entrywise images
in `ℝ`, so the map is `x ↦ (M.map (↑)) *ᵥ x + (↑) ∘ c`.

## References

* [C. Birkar, P. Cascini, C. Hacon, J. McKernan, *Existence of minimal models for varieties of log
  general type*][BCHM]
-/

namespace MMP

open Matrix

/-- Sets cut out by finitely many rational affine weak inequalities. -/
private def IneqPoly {n : ℕ} (S : Set (Fin n → ℝ)) : Prop :=
  ∃ I : Set ((Fin n → ℚ) × ℚ), I.Finite ∧ S = {x | ∀ f ∈ I, 0 ≤ Fourfold.ratAffineForm f x}

private def negForm {n : ℕ} (f : (Fin n → ℚ) × ℚ) : (Fin n → ℚ) × ℚ := (-f.1, -f.2)

private theorem ratAffineForm_negForm {n : ℕ} (f : (Fin n → ℚ) × ℚ) (x : Fin n → ℝ) :
    Fourfold.ratAffineForm (negForm f) x = - Fourfold.ratAffineForm f x := by
  simp [Fourfold.ratAffineForm, negForm, Finset.sum_neg_distrib, neg_mul]
  ring

private theorem ineqPoly_of_isRationalPolyhedron {n : ℕ} {S : Set (Fin n → ℝ)}
    (h : Fourfold.IsRationalPolyhedron S) : IneqPoly S := by
  obtain ⟨E, I, rfl⟩ := h
  refine ⟨((E : Set _) ∪ negForm '' (E : Set _)) ∪ (I : Set _),
    ((E.finite_toSet.union (E.finite_toSet.image _)).union I.finite_toSet), ?_⟩
  ext x
  simp only [Set.mem_setOf_eq, Set.mem_union, Set.mem_image, Finset.mem_coe]
  constructor
  · rintro ⟨hE, hI⟩ f ((hf | ⟨g, hg, rfl⟩) | hf)
    · rw [hE f hf]
    · rw [ratAffineForm_negForm, hE g hg]; simp
    · exact hI f hf
  · intro h
    refine ⟨fun f hf => le_antisymm ?_ (h f (Or.inl (Or.inl hf))), fun f hf => h f (Or.inr hf)⟩
    have := h (negForm f) (Or.inl (Or.inr ⟨f, hf, rfl⟩))
    rw [ratAffineForm_negForm] at this
    linarith

private theorem isRationalPolyhedron_of_ineqPoly {n : ℕ} {S : Set (Fin n → ℝ)}
    (h : IneqPoly S) : Fourfold.IsRationalPolyhedron S := by
  obtain ⟨I, hI, rfl⟩ := h
  refine ⟨∅, hI.toFinset, ?_⟩
  ext x
  simp

private theorem ineqPoly_inter {n : ℕ} {S T : Set (Fin n → ℝ)} (hS : IneqPoly S)
    (hT : IneqPoly T) : IneqPoly (S ∩ T) := by
  obtain ⟨I, hI, rfl⟩ := hS
  obtain ⟨J, hJ, rfl⟩ := hT
  refine ⟨I ∪ J, hI.union hJ, ?_⟩
  ext x
  simp only [Set.mem_inter_iff, Set.mem_setOf_eq, Set.mem_union]
  constructor
  · rintro ⟨h1, h2⟩ f (hf | hf)
    exacts [h1 f hf, h2 f hf]
  · intro h
    exact ⟨fun f hf => h f (Or.inl hf), fun f hf => h f (Or.inr hf)⟩

private theorem ineqPoly_forall {n : ℕ} {ι : Type*} [Finite ι]
    (g : ι → (Fin n → ℚ) × ℚ) :
    IneqPoly {x : Fin n → ℝ | ∀ i, 0 ≤ Fourfold.ratAffineForm (g i) x} := by
  refine ⟨Set.range g, Set.finite_range g, ?_⟩
  ext x
  simp

/-- Lift a form on the last `r` coordinates to the last `r` coordinates of `Fin (s + r)`. -/
private def liftForm (s r : ℕ) (f : (Fin r → ℚ) × ℚ) : (Fin (s + r) → ℚ) × ℚ :=
  (Fin.append (0 : Fin s → ℚ) f.1, f.2)

private theorem ratAffineForm_liftForm (s r : ℕ) (f : (Fin r → ℚ) × ℚ) (z : Fin (s + r) → ℝ) :
    Fourfold.ratAffineForm (liftForm s r f) z =
      Fourfold.ratAffineForm f (fun j => z (Fin.natAdd s j)) := by
  simp [Fourfold.ratAffineForm, liftForm, Fin.sum_univ_add]

private theorem ineqPoly_preimage_natAdd {s r : ℕ} {P : Set (Fin r → ℝ)} (hP : IneqPoly P) :
    IneqPoly {z : Fin (s + r) → ℝ | (fun j => z (Fin.natAdd s j)) ∈ P} := by
  obtain ⟨I, hI, rfl⟩ := hP
  refine ⟨liftForm s r '' I, hI.image _, ?_⟩
  ext z
  simp only [Set.mem_setOf_eq, Set.forall_mem_image, ratAffineForm_liftForm]

/-- The form `y_i - (M x)_i - c_i` on `Fin (s + r)`. -/
private def eqForm {s r : ℕ} (M : Matrix (Fin s) (Fin r) ℚ) (c : Fin s → ℚ) (i : Fin s) :
    (Fin (s + r) → ℚ) × ℚ :=
  (Fin.append (fun k => if k = i then 1 else 0) (fun j => - M i j), - c i)

private theorem ratAffineForm_eqForm {s r : ℕ} (M : Matrix (Fin s) (Fin r) ℚ) (c : Fin s → ℚ)
    (i : Fin s) (z : Fin (s + r) → ℝ) :
    Fourfold.ratAffineForm (eqForm M c i) z =
      z (Fin.castAdd r i) - (∑ j, (M i j : ℝ) * z (Fin.natAdd s j) + c i) := by
  simp [Fourfold.ratAffineForm, eqForm, Fin.sum_univ_add, Finset.sum_neg_distrib, neg_mul,
    apply_ite (fun q : ℚ => (q : ℝ)), ite_mul]
  ring

private theorem ineqPoly_graph {r s : ℕ} {P : Set (Fin r → ℝ)} (hP : IneqPoly P)
    (M : Matrix (Fin s) (Fin r) ℚ) (c : Fin s → ℚ) :
    IneqPoly {z : Fin (s + r) → ℝ | (fun j => z (Fin.natAdd s j)) ∈ P ∧
      ∀ i, z (Fin.castAdd r i) = ∑ j, (M i j : ℝ) * z (Fin.natAdd s j) + c i} := by
  have h := ineqPoly_inter (ineqPoly_inter (ineqPoly_preimage_natAdd (s := s) hP)
    (ineqPoly_forall (fun i => eqForm M c i)))
    (ineqPoly_forall (fun i => negForm (eqForm M c i)))
  convert h using 1
  ext z
  simp only [Set.mem_setOf_eq, Set.mem_inter_iff, ratAffineForm_negForm, ratAffineForm_eqForm]
  constructor
  · rintro ⟨hz, hy⟩
    refine ⟨⟨hz, fun i => ?_⟩, fun i => ?_⟩ <;> simp [hy i]
  · rintro ⟨⟨hz, h1⟩, h2⟩
    refine ⟨hz, fun i => ?_⟩
    linarith [h1 i, h2 i]

private theorem exists_between_finite {L U : Set ℝ} (hL : L.Finite) (hU : U.Finite)
    (h : ∀ l ∈ L, ∀ u ∈ U, l ≤ u) : ∃ t, (∀ l ∈ L, l ≤ t) ∧ ∀ u ∈ U, t ≤ u := by
  rcases L.eq_empty_or_nonempty with rfl | hne
  · exact ⟨sInf U, by simp, fun u hu => csInf_le hU.bddBelow hu⟩
  · exact ⟨sSup L, fun l hl => le_csSup hL.bddAbove hl,
      fun u hu => csSup_le hne fun l hl => h l hl u hu⟩

/-- Forget the last coordinate of a form on `Fin (n + 1)`. -/
private def dropForm {n : ℕ} (f : (Fin (n + 1) → ℚ) × ℚ) : (Fin n → ℚ) × ℚ :=
  (fun j => f.1 (Fin.castSucc j), f.2)

private def combForm {n : ℕ} (α β : ℚ) (f g : (Fin n → ℚ) × ℚ) : (Fin n → ℚ) × ℚ :=
  (α • f.1 + β • g.1, α * f.2 + β * g.2)

private theorem ratAffineForm_combForm {n : ℕ} (α β : ℚ) (f g : (Fin n → ℚ) × ℚ)
    (x : Fin n → ℝ) :
    Fourfold.ratAffineForm (combForm α β f g) x =
      α * Fourfold.ratAffineForm f x + β * Fourfold.ratAffineForm g x := by
  simp only [Fourfold.ratAffineForm, combForm, Pi.add_apply, Pi.smul_apply, smul_eq_mul,
    Rat.cast_add, Rat.cast_mul, add_mul, Finset.sum_add_distrib, mul_add, Finset.mul_sum]
  push_cast
  have h1 : ∀ j, (α : ℝ) * (f.1 j : ℝ) * x j = (α : ℝ) * ((f.1 j : ℝ) * x j) := fun j => by ring
  have h2 : ∀ j, (β : ℝ) * (g.1 j : ℝ) * x j = (β : ℝ) * ((g.1 j : ℝ) * x j) := fun j => by ring
  simp only [h1, h2]
  ring

private theorem ratAffineForm_snoc {n : ℕ} (f : (Fin (n + 1) → ℚ) × ℚ) (x : Fin n → ℝ) (t : ℝ) :
    Fourfold.ratAffineForm f (Fin.snoc (α := fun _ => ℝ) x t) =
      Fourfold.ratAffineForm (dropForm f) x + (f.1 (Fin.last n) : ℝ) * t := by
  simp only [Fourfold.ratAffineForm, dropForm, Fin.sum_univ_castSucc, Fin.snoc_castSucc,
    Fin.snoc_last]
  ring

private theorem ratAffineForm_dropForm_add_nonneg {n : ℕ} (f : (Fin (n + 1) → ℚ) × ℚ)
    (z : Fin (n + 1) → ℝ) (h : 0 ≤ Fourfold.ratAffineForm f z) :
    0 ≤ Fourfold.ratAffineForm (dropForm f) (fun i => z (Fin.castSucc i)) +
      (f.1 (Fin.last n) : ℝ) * z (Fin.last n) := by
  have hz' : z = Fin.snoc (α := fun _ => ℝ) (fun i => z (Fin.castSucc i)) (z (Fin.last n)) :=
    (Fin.snoc_init_self z).symm
  rw [← ratAffineForm_snoc, ← hz']
  exact h

private theorem exists_between_of_combForm {n : ℕ} {A B : Set ((Fin (n + 1) → ℚ) × ℚ)}
    (hA : A.Finite) (hB : B.Finite) (x : Fin n → ℝ)
    (hApos : ∀ f ∈ A, 0 < f.1 (Fin.last n)) (hBneg : ∀ f ∈ B, f.1 (Fin.last n) < 0)
    (hx : ∀ f ∈ A, ∀ g ∈ B, 0 ≤ Fourfold.ratAffineForm
      (combForm (-(g.1 (Fin.last n))) (f.1 (Fin.last n)) (dropForm f) (dropForm g)) x) :
    ∃ t : ℝ,
      (∀ l ∈ (fun f => -Fourfold.ratAffineForm (dropForm f) x / (f.1 (Fin.last n) : ℝ)) '' A,
        l ≤ t) ∧
      ∀ u ∈ (fun f => -Fourfold.ratAffineForm (dropForm f) x / (f.1 (Fin.last n) : ℝ)) '' B,
        t ≤ u :=
  exists_between_finite (hA.image _) (hB.image _) (by
    rintro _ ⟨f, hf, rfl⟩ _ ⟨g, hg, rfl⟩
    have := hx f hf g hg
    rw [ratAffineForm_combForm] at this
    push_cast at this
    have hp : (0 : ℝ) < f.1 (Fin.last n) := by exact_mod_cast hApos f hf
    have hn : (g.1 (Fin.last n) : ℝ) < 0 := by exact_mod_cast hBneg g hg
    rw [div_le_iff₀ hp, div_mul_eq_mul_div, le_div_iff_of_neg hn]
    nlinarith)

/-- One step of Fourier–Motzkin elimination. -/
private theorem ineqPoly_image_castSucc {n : ℕ} {S : Set (Fin (n + 1) → ℝ)} (hS : IneqPoly S) :
    IneqPoly ((fun (z : Fin (n + 1) → ℝ) (i : Fin n) => z (Fin.castSucc i)) '' S) := by
  obtain ⟨I, hI, rfl⟩ := hS
  let A : Set ((Fin (n + 1) → ℚ) × ℚ) := {f | f ∈ I ∧ 0 < f.1 (Fin.last n)}
  let B : Set ((Fin (n + 1) → ℚ) × ℚ) := {f | f ∈ I ∧ f.1 (Fin.last n) < 0}
  let Z : Set ((Fin (n + 1) → ℚ) × ℚ) := {f | f ∈ I ∧ f.1 (Fin.last n) = 0}
  have hA : A.Finite := hI.subset fun f hf => hf.1
  have hB : B.Finite := hI.subset fun f hf => hf.1
  have hZ : Z.Finite := hI.subset fun f hf => hf.1
  refine ⟨dropForm '' Z ∪ Set.image2 (fun f g => combForm (-(g.1 (Fin.last n)))
    (f.1 (Fin.last n)) (dropForm f) (dropForm g)) A B,
    (hZ.image _).union (hA.image2 _ hB), ?_⟩
  ext x
  simp only [Set.mem_image, Set.mem_setOf_eq]
  constructor
  · rintro ⟨z, hz, rfl⟩
    have key := fun f (hf : f ∈ I) => ratAffineForm_dropForm_add_nonneg f z (hz f hf)
    intro g hg
    rcases hg with ⟨f, hf, rfl⟩ | hg
    · have := key f hf.1
      rw [hf.2] at this
      simpa using this
    · obtain ⟨f, hf, g', hg', rfl⟩ := Set.mem_image2.1 hg
      have h1 := key f hf.1
      have h2 := key g' hg'.1
      have hp : (0 : ℝ) < f.1 (Fin.last n) := by exact_mod_cast hf.2
      have hn : (g'.1 (Fin.last n) : ℝ) < 0 := by exact_mod_cast hg'.2
      rw [ratAffineForm_combForm]
      push_cast
      nlinarith [mul_nonneg (neg_nonneg.2 hn.le) h1, mul_nonneg hp.le h2]
  · intro hx
    obtain ⟨t, htL, htU⟩ := exists_between_of_combForm hA hB x (fun f hf => hf.2)
      (fun f hf => hf.2) fun f hf g hg => hx _ (Or.inr (Set.mem_image2_of_mem hf hg))
    refine ⟨Fin.snoc (α := fun _ => ℝ) x t, ?_, ?_⟩
    · intro f hf
      rw [ratAffineForm_snoc]
      rcases lt_trichotomy (f.1 (Fin.last n)) 0 with hneg | hzero | hpos
      · have hn : (f.1 (Fin.last n) : ℝ) < 0 := by exact_mod_cast hneg
        have := htU _ ⟨f, ⟨hf, hneg⟩, rfl⟩
        rw [le_div_iff_of_neg hn] at this
        linarith
      · have := hx _ (Or.inl ⟨f, ⟨hf, hzero⟩, rfl⟩)
        rw [hzero]
        simpa using this
      · have hp : (0 : ℝ) < f.1 (Fin.last n) := by exact_mod_cast hpos
        have := htL _ ⟨f, ⟨hf, hpos⟩, rfl⟩
        rw [div_le_iff₀ hp] at this
        linarith
    · funext i
      simp [Fin.snoc_castSucc]

private theorem ineqPoly_image_castAdd :
    ∀ (r s : ℕ) (S : Set (Fin (s + r) → ℝ)), IneqPoly S →
      IneqPoly ((fun (z : Fin (s + r) → ℝ) (i : Fin s) => z (Fin.castAdd r i)) '' S)
  | 0, s, S, h => by
    have e : (fun (z : Fin (s + 0) → ℝ) (i : Fin s) => z (Fin.castAdd 0 i)) '' S = S := by
      ext y
      constructor
      · rintro ⟨z, hz, rfl⟩
        exact hz
      · intro hy
        exact ⟨y, hy, rfl⟩
    rwa [e]
  | r + 1, s, S, h => by
    have h2 := ineqPoly_image_castAdd r s _ (ineqPoly_image_castSucc (n := s + r) h)
    rwa [Set.image_image] at h2

/-- **Fourier–Motzkin.** The image of a rational polyhedron `P ⊆ ℝ^r` under the affine map
`x ↦ M x + c`, with `M` an `s × r` rational matrix and `c ∈ ℚ^s`, is a rational polyhedron
in `ℝ^s`. -/
@[mmp "lem_bfm_fourier_motzkin"]
public theorem IsRationalPolyhedron.image_mulVec_add {r s : ℕ} {P : Set (Fin r → ℝ)}
    (hP : IsRationalPolyhedron P) (M : Matrix (Fin s) (Fin r) ℚ) (c : Fin s → ℚ) :
    IsRationalPolyhedron
      ((fun x : Fin r → ℝ => M.map ((↑) : ℚ → ℝ) *ᵥ x + fun i => (c i : ℝ)) '' P) := by
  have himg := ineqPoly_image_castAdd r s _
    (ineqPoly_graph (ineqPoly_of_isRationalPolyhedron hP) M c)
  have e : (fun (z : Fin (s + r) → ℝ) (i : Fin s) => z (Fin.castAdd r i)) ''
      {z : Fin (s + r) → ℝ | (fun j => z (Fin.natAdd s j)) ∈ P ∧
        ∀ i, z (Fin.castAdd r i) = ∑ j, (M i j : ℝ) * z (Fin.natAdd s j) + c i} =
      (fun x : Fin r → ℝ => M.map ((↑) : ℚ → ℝ) *ᵥ x + fun i => (c i : ℝ)) '' P := by
    ext y
    constructor
    · rintro ⟨z, ⟨hz, hy⟩, rfl⟩
      refine ⟨fun j => z (Fin.natAdd s j), hz, ?_⟩
      funext i
      simp [Matrix.mulVec, dotProduct, hy i]
    · rintro ⟨x, hx, rfl⟩
      refine ⟨Fin.append (M.map ((↑) : ℚ → ℝ) *ᵥ x + fun i => (c i : ℝ)) x, ⟨?_, ?_⟩, ?_⟩
      · simpa using hx
      · intro i
        simp [Matrix.mulVec, dotProduct]
      · funext i
        simp
  rw [e] at himg
  exact isRationalPolyhedron_of_ineqPoly himg

end MMP
