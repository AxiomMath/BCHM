module
public import MMP.AlgebraicGeometry.Toroidal.CobordantBlowup.Centre.Defs
public import MMP.AlgebraicGeometry.Toroidal.LogSmooth.Defs
public import MMP.AlgebraicGeometry.Toroidal.CobordantBlowup.Centre.ModelReesAlgebra
public import MMP.AlgebraicGeometry.Toric.ModelMonoidToric
public import MMP.AlgebraicGeometry.Toroidal.CobordantBlowup.Centre.WeightedSectionIdealChartModel
public import MMP.AlgebraicGeometry.Toroidal.CobordantBlowup.Centre.WeightedSectionIdealQuasiCoherent
public import StacksFrontier.AlgebraicGeometry.Descent.EtaleLocal.FiniteTypeLocalAtSource
public import StacksFrontier.AlgebraicGeometry.MoreMorphisms.PerfectMorphism.Flat

/-!
# The Rees algebra of a centre is of finite type

Let `(B, D_B)` be an SNC base over a field `k`, `(W, D_W, f)` a log smooth `B`-scheme and
`J = K^{1/d}` a centre on `W` (`IsToroidalCentre`). The Rees algebra
`A(J) = ⨁_{e ∈ ℤ} J_e(K, d) s^{-e} ⊆ 𝒪_W[s, s⁻¹]` (`weightedReesAlgebra`) is a quasi-coherent
`𝒪_W`-algebra of finite type: over every affine open `U ⊆ W` its sections `A(J)(U)` form a
finitely generated `Γ(W, U)`-subalgebra of `Γ(W, U)[s, s⁻¹]`. Consequently `Spec_W A(J)`, which is
covered by the affine schemes `Spec A(J)(U)`, is locally of finite type over `k`, and in
particular locally noetherian.

The proof is local. Over an adapted chart `(φ, ψ)` with parameters `z_1, …, z_n` and monomials
`χ^{q_1}, …, χ^{q_r}`, the flat base change of `A(J)` to the chart is the flat base change of the
model Rees algebra `A(K_1^{1/d})` on `Spec k[Q][z_1, …, z_n]`, which is the finitely generated
algebra `k[Γ][z'_1, …, z'_n]` of the model monoid `Γ`; off `V(K)` one has `A(J) = 𝒪_W[s, s⁻¹]`.
Finite generation then descends from a finite étale-and-Zariski cover of `U` by faithfully flat
descent.

## Main results

* `IsToroidalCentre.exists_fg_subalgebra_eq_weightedReesAlgebra`: for every affine open `U`,
  `A(J)(U)` is a finitely generated `Γ(W, U)`-subalgebra of `Γ(W, U)[T;T⁻¹]`, its spectrum is
  locally of finite type over `k`, and it is a noetherian ring.

## Implementation notes

* The relative spectrum `Spec_W A(J)` is glued from the affine pieces `Spec A(J)(U)` over the
  affine opens `U` of `W`; its properties of being of finite type over `W` and locally of finite
  type over `k`, and of being locally noetherian, are local and are stated on these pieces. The
  morphism `Spec A(J)(U) → Spec k` is the composite
  `Spec A(J)(U) → Spec Γ(W, U) → W → B → Spec k`.
* The morphism `Spec_W A(J) → W` is affine, so `Spec_W A(J)` is separated over `k` (and of finite
  type over `k`, hence noetherian) as soon as `W` is; the standing convention of [wlodarczyk2023]
  that all schemes are separated and of finite type over `ℂ` is not imposed on `W` here.
* [wlodarczyk2023] works over `ℂ`; the base field here is an arbitrary field `k`.

## References

* [J. Włodarczyk, *Functorial resolution except for toroidal locus. Toroidal
  compactification*][wlodarczyk2023]
* [The Stacks project][stacks-project], Tag 00QP
-/

public section

open CategoryTheory AlgebraicGeometry LaurentPolynomial

universe u

namespace MMP

namespace ReesFt

section Basic

variable {R : Type*} [CommRing R]

/-- The Laurent polynomial is the sum of its monomials. -/
private theorem eq_sum_monomials (F : R[T;T⁻¹]) :
    F = ∑ n ∈ F.coeff.support, (C (F.coeff n) * T n : R[T;T⁻¹]) := by
  conv_lhs => rw [← AddMonoidAlgebra.sum_single F]
  rw [Finsupp.sum]
  refine Finset.sum_congr rfl fun n _ => ?_
  rw [← single_eq_C_mul_T]

private theorem coeff_C_mul_T (a : R) (n m : ℤ) :
    (C a * T n : R[T;T⁻¹]).coeff m = if m = n then a else 0 := by
  rw [← single_eq_C_mul_T, AddMonoidAlgebra.coeff_single]
  try simp [Finsupp.single_apply, eq_comm]

private theorem coeff_add' (f g : R[T;T⁻¹]) (n : ℤ) :
    (f + g).coeff n = f.coeff n + g.coeff n := by
  simp [AddMonoidAlgebra.coeff_add]

private theorem coeff_algebraMap (r : R) (m : ℤ) :
    (algebraMap R R[T;T⁻¹] r).coeff m = if m = 0 then r else 0 := by
  have : algebraMap R R[T;T⁻¹] r = C r * T 0 := by rw [T_zero, mul_one]; rfl
  rw [this, coeff_C_mul_T]

end Basic

section Graded

variable {R : Type*} [CommRing R]

/-- The subalgebra of Laurent polynomials whose coefficient of `T^{-e}` lies in `H e`. -/
private def gradedSubalgebra (H : ℤ → Ideal R) (h0 : H 0 = ⊤)
    (hmul : ∀ e e', H e * H e' ≤ H (e + e')) : Subalgebra R R[T;T⁻¹] where
  carrier := {F | ∀ e : ℤ, F.coeff (-e) ∈ H e}
  mul_mem' {x y} hx hy := by
    intro m
    show (x * y).coeff (-m) ∈ _
    rw [AddMonoidAlgebra.mul_apply]
    refine Ideal.sum_mem _ fun a _ => Ideal.sum_mem _ fun b _ => ?_
    dsimp only
    split_ifs with h
    · have h1 := Ideal.mul_mem_mul (hx (-a)) (hy (-b))
      simp only [neg_neg] at h1
      have h2 := hmul (-a) (-b) h1
      have e : -a + -b = m := by omega
      rwa [e] at h2
    · exact zero_mem _
  add_mem' {x y} hx hy := by
    intro m
    show (x + y).coeff (-m) ∈ _
    rw [coeff_add']
    exact add_mem (hx m) (hy m)
  algebraMap_mem' r := by
    intro m
    show (algebraMap R R[T;T⁻¹] r).coeff (-m) ∈ _
    rw [coeff_algebraMap]
    split_ifs with h
    · have : m = 0 := by omega
      subst this
      rw [h0]; trivial
    · exact zero_mem _

private theorem mem_gradedSubalgebra (H : ℤ → Ideal R) (h0 : H 0 = ⊤)
    (hmul : ∀ e e', H e * H e' ≤ H (e + e')) (F : R[T;T⁻¹]) :
    F ∈ gradedSubalgebra H h0 hmul ↔ ∀ e : ℤ, F.coeff (-e) ∈ H e := Iff.rfl

end Graded

section Span

variable {R R' : Type*} [CommRing R] [CommRing R']

/-- The base change map of Laurent polynomials. -/
private noncomputable abbrev tau (σ : R →+* R') : R[T;T⁻¹] →+* R'[T;T⁻¹] :=
  AddMonoidAlgebra.mapRingHom ℤ σ

private theorem tau_C_mul_T (σ : R →+* R') (a : R) (n : ℤ) :
    tau σ (C a * T n) = C (σ a) * T n := by
  rw [← single_eq_C_mul_T, ← single_eq_C_mul_T, AddMonoidAlgebra.mapRingHom_single]

private theorem coeff_tau (σ : R →+* R') (F : R[T;T⁻¹]) (n : ℤ) :
    (tau σ F).coeff n = σ (F.coeff n) :=
  AddMonoidAlgebra.coeff_mapRingHom σ F n

/-- The homogeneous elements `a s^n` with `a ∈ H (-n)`. -/
private def monoSet (H : ℤ → Ideal R) : Set R[T;T⁻¹] :=
  {F | ∃ (n : ℤ) (a : R), a ∈ H (-n) ∧ F = C a * T n}

/-- A Laurent polynomial whose coefficients lie in the extended ideals is a combination of the
images of finitely many homogeneous elements. -/
private theorem exists_finset_span (H : ℤ → Ideal R) (σ : R →+* R') (F : R'[T;T⁻¹])
    (hF : ∀ e : ℤ, F.coeff (-e) ∈ (H e).map σ) :
    ∃ s : Finset R[T;T⁻¹], (↑s ⊆ monoSet H) ∧ F ∈ Submodule.span R' (tau σ '' (s : Set _)) := by
  classical
  let P : R'[T;T⁻¹] → Prop := fun F => ∃ s : Finset R[T;T⁻¹], (↑s ⊆ monoSet H) ∧
    F ∈ Submodule.span R' (tau σ '' (s : Set _))
  have hadd : ∀ x y, P x → P y → P (x + y) := by
    rintro x y ⟨s, hs, hx⟩ ⟨t, ht, hy⟩
    refine ⟨s ∪ t, ?_, ?_⟩
    · rw [Finset.coe_union]; exact Set.union_subset hs ht
    · refine add_mem (Submodule.span_mono ?_ hx) (Submodule.span_mono ?_ hy)
      · exact Set.image_mono (by simp)
      · exact Set.image_mono (by simp)
  have hzero : P 0 := ⟨∅, by simp, by simp⟩
  have hmono : ∀ (n : ℤ) (c : R'), c ∈ (H (-n)).map σ → P (C c * T n) := by
    intro n c hc
    have hc' : c ∈ Submodule.span R' (σ '' (H (-n) : Set R)) := hc
    clear hc
    induction hc' using Submodule.span_induction with
    | mem x hx =>
      obtain ⟨a, ha, rfl⟩ := hx
      refine ⟨{C a * T n}, ?_, ?_⟩
      · intro y hy
        rw [Finset.coe_singleton, Set.mem_singleton_iff] at hy
        exact ⟨n, a, ha, hy⟩
      · refine Submodule.subset_span ⟨C a * T n, by simp, ?_⟩
        exact tau_C_mul_T σ a n
    | zero =>
      have : (C 0 * T n : R'[T;T⁻¹]) = 0 := by simp
      rw [this]; exact hzero
    | add x y _ _ hx hy =>
      have : (C (x + y) * T n : R'[T;T⁻¹]) = C x * T n + C y * T n := by
        rw [map_add, add_mul]
      rw [this]; exact hadd _ _ hx hy
    | smul r x _ hx =>
      obtain ⟨s, hs, hx⟩ := hx
      refine ⟨s, hs, ?_⟩
      have : (C (r • x) * T n : R'[T;T⁻¹]) = r • (C x * T n) := by
        rw [smul_eq_C_mul, smul_eq_mul, map_mul, mul_assoc]
      rw [this]; exact Submodule.smul_mem _ _ hx
  have hsum : P (∑ n ∈ F.coeff.support, (C (F.coeff n) * T n : R'[T;T⁻¹])) := by
    refine Finset.sum_induction _ P hadd hzero fun n _ => ?_
    refine hmono n _ ?_
    have := hF (-n)
    rwa [neg_neg] at this
  rwa [← eq_sum_monomials F] at hsum

end Span

section Descent

variable {R : Type*} [CommRing R] {ι : Type*} [Finite ι] (R' : ι → Type*)
  [∀ i, CommRing (R' i)] [∀ i, Algebra R (R' i)] [∀ i, Module.Flat R (R' i)]

private theorem single_mem_map (J : Ideal R) [Fintype ι] [DecidableEq ι] (i : ι) (y : R' i)
    (hy : y ∈ J.map (algebraMap R (R' i))) :
    (Pi.single i y : ∀ i, R' i) ∈ J.map (algebraMap R (∀ i, R' i)) := by
  have hy' : y ∈ Submodule.span (R' i) (algebraMap R (R' i) '' (J : Set R)) := hy
  clear hy
  induction hy' using Submodule.span_induction with
  | mem x hx =>
    obtain ⟨a, ha, rfl⟩ := hx
    have : (Pi.single i (algebraMap R (R' i) a) : ∀ i, R' i) =
        Pi.single i 1 * algebraMap R (∀ i, R' i) a := by
      funext l
      by_cases h : l = i
      · subst h; simp
      · simp [h]
    rw [this]
    exact Ideal.mul_mem_left _ _ (Ideal.mem_map_of_mem _ ha)
  | zero => simp
  | add x y _ _ hx hy =>
    rw [Pi.single_add]; exact add_mem hx hy
  | smul c x _ hx =>
    rw [smul_eq_mul, Pi.single_mul]
    exact Ideal.mul_mem_left _ _ hx

/-- An ideal is determined by its extensions along a jointly surjective finite family of flat
algebras. -/
private theorem ideal_le_of_family
    (hcov : ∀ p : PrimeSpectrum R, ∃ i, p ∈ Set.range (PrimeSpectrum.comap (algebraMap R (R' i))))
    (J J' : Ideal R)
    (h : ∀ i, ∀ x ∈ J', algebraMap R (R' i) x ∈ J.map (algebraMap R (R' i))) : J' ≤ J := by
  classical
  haveI : Fintype ι := Fintype.ofFinite ι
  have hflat : Module.Flat R (∀ i, R' i) := by
    have : Module.Flat R (DirectSum ι R') := inferInstance
    exact Module.Flat.of_linearEquiv (DirectSum.linearEquivFunOnFintype R ι R').symm
  have hsurj : Function.Surjective (PrimeSpectrum.comap (algebraMap R (∀ i, R' i))) := by
    intro p
    obtain ⟨j, q, hq⟩ := hcov p
    refine ⟨q.comap (Pi.evalRingHom R' j), ?_⟩
    rw [← hq]
    rfl
  haveI : Module.FaithfullyFlat R (∀ i, R' i) := Module.FaithfullyFlat.of_comap_surjective hsurj
  intro x hx
  rw [← Ideal.comap_map_eq_self_of_faithfullyFlat (B := ∀ i, R' i) J, Ideal.mem_comap]
  have : algebraMap R (∀ i, R' i) x = ∑ i, (Pi.single i (algebraMap R (R' i) x) : ∀ i, R' i) := by
    rw [Finset.univ_sum_single]; rfl
  rw [this]
  exact Ideal.sum_mem _ fun i _ => single_mem_map R' J i _ (h i x hx)

/-- **Descent of finite generation of a graded algebra** along a finite jointly surjective family
of flat algebras: if `A ⊆ R[T;T⁻¹]` consists of the Laurent polynomials whose coefficient of
`T^{-e}` lies in `I e`, and the analogous algebras over the `R' i` (the coefficients lying in the
extended ideals) are finitely generated, then `A` is finitely generated. -/
private theorem fg_of_flat_cover (I : ℤ → Ideal R) (A : Subalgebra R R[T;T⁻¹])
    (hA : ∀ F, F ∈ A ↔ ∀ e : ℤ, F.coeff (-e) ∈ I e)
    (hcov : ∀ p : PrimeSpectrum R, ∃ i, p ∈ Set.range (PrimeSpectrum.comap (algebraMap R (R' i))))
    (hloc : ∀ i, ∃ G : Finset (R' i)[T;T⁻¹],
      (∀ g ∈ G, ∀ e : ℤ, g.coeff (-e) ∈ (I e).map (algebraMap R (R' i))) ∧
      ∀ F : (R' i)[T;T⁻¹], (∀ e : ℤ, F.coeff (-e) ∈ (I e).map (algebraMap R (R' i))) →
        F ∈ Algebra.adjoin (R' i) (G : Set _)) : A.FG := by
  classical
  haveI : Fintype ι := Fintype.ofFinite ι
  choose G hG1 hG2 using hloc
  have hs : ∀ (i : ι) (g : G i), ∃ s : Finset R[T;T⁻¹], (↑s ⊆ monoSet I) ∧
      (g : (R' i)[T;T⁻¹]) ∈ Submodule.span (R' i) (tau (algebraMap R (R' i)) '' (s : Set _)) :=
    fun i g => exists_finset_span I _ _ (hG1 i g.1 g.2)
  choose s hs1 hs2 using hs
  let E : Finset R[T;T⁻¹] := Finset.univ.biUnion fun p : (Σ i, G i) => s p.1 p.2
  have hmono_mem : ∀ F ∈ monoSet I, F ∈ A := by
    rintro F ⟨n, a, ha, rfl⟩
    rw [hA]
    intro e
    rw [coeff_C_mul_T]
    split_ifs with h
    · have : n = -e := by omega
      subst this; simpa using ha
    · exact zero_mem _
  have hEA : (E : Set R[T;T⁻¹]) ⊆ A := by
    intro F hF
    simp only [E, Finset.coe_biUnion, Finset.coe_univ, Set.mem_univ, Set.iUnion_true,
      Set.mem_iUnion] at hF
    obtain ⟨p, hp⟩ := hF
    exact hmono_mem F (hs1 p.1 p.2 hp)
  let A₀ : Subalgebra R R[T;T⁻¹] := Algebra.adjoin R (E : Set R[T;T⁻¹])
  have hA₀A : A₀ ≤ A := Algebra.adjoin_le hEA
  let I₀ : ℤ → Ideal R := fun e =>
    { carrier := {c | (C c * T (-e) : R[T;T⁻¹]) ∈ A₀}
      add_mem' := fun {a b} ha hb => by
        show (C (a + b) * T (-e) : R[T;T⁻¹]) ∈ A₀
        rw [map_add, add_mul]; exact add_mem ha hb
      zero_mem' := by
        show (C 0 * T (-e) : R[T;T⁻¹]) ∈ A₀
        simp
      smul_mem' := fun r {c} hc => by
        show (C (r • c) * T (-e) : R[T;T⁻¹]) ∈ A₀
        have : (C (r • c) * T (-e) : R[T;T⁻¹]) = r • (C c * T (-e)) := by
          rw [smul_eq_C_mul, smul_eq_mul, map_mul, mul_assoc]
        rw [this]
        exact A₀.smul_mem hc r }
  have hI₀ : ∀ e c, c ∈ I₀ e ↔ (C c * T (-e) : R[T;T⁻¹]) ∈ A₀ := fun e c => Iff.rfl
  have hI₀0 : I₀ 0 = ⊤ := by
    rw [Ideal.eq_top_iff_one, hI₀]
    simpa using A₀.one_mem
  have hI₀mul : ∀ e e', I₀ e * I₀ e' ≤ I₀ (e + e') := by
    intro e e'
    rw [Ideal.mul_le]
    intro c hc c' hc'
    rw [hI₀] at hc hc' ⊢
    have := mul_mem hc hc'
    convert this using 1
    rw [map_mul, mul_mul_mul_comm, ← T_add]
    congr 3
    ring
  have hEmem : ∀ F ∈ E, ∀ e : ℤ, F.coeff (-e) ∈ I₀ e := by
    intro F hF e
    have hF' : F ∈ monoSet I := by
      simp only [E, Finset.mem_biUnion, Finset.mem_univ, true_and] at hF
      obtain ⟨p, hp⟩ := hF
      exact hs1 p.1 p.2 hp
    obtain ⟨n, a, ha, hFeq⟩ := hF'
    subst hFeq
    rw [coeff_C_mul_T]
    split_ifs with h
    · rw [hI₀]
      have : n = -e := by omega
      subst this
      exact Algebra.subset_adjoin (Finset.mem_coe.2 hF)
    · exact zero_mem _
  have hkey : ∀ i, ∀ e : ℤ, ∀ x ∈ I e,
      algebraMap R (R' i) x ∈ (I₀ e).map (algebraMap R (R' i)) := by
    intro i e x hx
    let σ := algebraMap R (R' i)
    let H' : ℤ → Ideal (R' i) := fun e => (I₀ e).map σ
    have h0' : H' 0 = ⊤ := by
      show Ideal.map σ (I₀ 0) = ⊤
      rw [hI₀0]; exact Ideal.map_top σ
    have hmul' : ∀ e e', H' e * H' e' ≤ H' (e + e') := by
      intro e e'
      simp only [H']
      rw [← Ideal.map_mul]
      exact Ideal.map_mono (hI₀mul e e')
    let GS := gradedSubalgebra H' h0' hmul'
    have hgen : ∀ g ∈ G i, g ∈ GS := by
      intro g hg
      have hg2 := hs2 i ⟨g, hg⟩
      have hsub : Submodule.span (R' i) (tau σ '' (s i ⟨g, hg⟩ : Set _)) ≤ GS.toSubmodule := by
        rw [Submodule.span_le]
        rintro _ ⟨h, hh, rfl⟩
        show tau σ h ∈ GS
        rw [mem_gradedSubalgebra]
        intro e
        rw [coeff_tau]
        refine Ideal.mem_map_of_mem _ (hEmem h ?_ e)
        exact Finset.mem_biUnion.2 ⟨⟨i, ⟨g, hg⟩⟩, Finset.mem_univ _, Finset.mem_coe.1 hh⟩
      exact hsub hg2
    have hF : (C (σ x) * T (-e) : (R' i)[T;T⁻¹]) ∈ Algebra.adjoin (R' i) (G i : Set _) := by
      apply hG2
      intro e'
      rw [coeff_C_mul_T]
      split_ifs with h
      · have : e' = e := by omega
        subst this; exact Ideal.mem_map_of_mem _ hx
      · exact zero_mem _
    have hF' : (C (σ x) * T (-e) : (R' i)[T;T⁻¹]) ∈ GS := by
      have : Algebra.adjoin (R' i) (G i : Set _) ≤ GS := Algebra.adjoin_le fun g hg => hgen g hg
      exact this hF
    have := (mem_gradedSubalgebra H' h0' hmul' _).1 hF' e
    rwa [coeff_C_mul_T, if_pos rfl] at this
  have hle : ∀ e, I e ≤ I₀ e := fun e =>
    ideal_le_of_family R' hcov (I₀ e) (I e) (fun i x hx => hkey i e x hx)
  have hAA₀ : A ≤ A₀ := by
    intro F hF
    rw [eq_sum_monomials F]
    refine sum_mem fun n _ => ?_
    have h1 := hle (-n) ((hA F).1 hF (-n))
    rw [neg_neg] at h1
    have h2 := (hI₀ (-n) _).1 h1
    rwa [neg_neg] at h2
  exact ⟨E, le_antisymm (Algebra.adjoin_le hEA) hAA₀⟩

end Descent

section Model

variable {k P R₁ R' : Type*} [CommRing k] [CommRing P] [Algebra k P] [CommRing R₁] [CommRing R']

/-- **Base change of a finitely generated model.** Let `P` be a finitely generated `k`-algebra
and `Ψ : P → R₁[T;T⁻¹]` a ring map, compatible with `k`, whose image is the set of Laurent
polynomials with coefficient of `T^{-e}` in `H e`. Then for every ring map `R₁ → R'` the set of
Laurent polynomials over `R'` with coefficient of `T^{-e}` in `(H e) R'` is generated, as an
`R'`-algebra, by finitely many elements of this set. -/
private theorem exists_gens_of_range [Algebra.FiniteType k P] (Ψ : P →+* R₁[T;T⁻¹])
    (hΨk : ∀ c : k, ∃ r : R₁, Ψ (algebraMap k P c) = C r)
    (H : ℤ → Ideal R₁) (hrange : ∀ F, F ∈ Set.range Ψ ↔ ∀ e : ℤ, F.coeff (-e) ∈ H e)
    (ς : R₁ →+* R') :
    ∃ G : Finset R'[T;T⁻¹], (∀ g ∈ G, ∀ e : ℤ, g.coeff (-e) ∈ (H e).map ς) ∧
      ∀ F : R'[T;T⁻¹], (∀ e : ℤ, F.coeff (-e) ∈ (H e).map ς) →
        F ∈ Algebra.adjoin R' (G : Set R'[T;T⁻¹]) := by
  classical
  obtain ⟨t, ht⟩ := (Algebra.FiniteType.out : (⊤ : Subalgebra k P).FG)
  refine ⟨t.image fun p => tau ς (Ψ p), ?_, ?_⟩
  · intro g hg e
    obtain ⟨p, -, rfl⟩ := Finset.mem_image.1 hg
    rw [coeff_tau]
    exact Ideal.mem_map_of_mem _ ((hrange _).1 ⟨p, rfl⟩ e)
  · intro F hF
    obtain ⟨s, hs, hFs⟩ := exists_finset_span H ς F hF
    have hall : ∀ p : P, tau ς (Ψ p) ∈
        Algebra.adjoin R' ((t.image fun p => tau ς (Ψ p) : Finset R'[T;T⁻¹]) : Set R'[T;T⁻¹]) := by
      intro p
      have hp : p ∈ Algebra.adjoin k (t : Set P) := by rw [ht]; trivial
      induction hp using Algebra.adjoin_induction with
      | mem x hx =>
        exact Algebra.subset_adjoin (by simpa using ⟨x, hx, rfl⟩)
      | algebraMap c =>
        obtain ⟨r, hr⟩ := hΨk c
        have h1 : tau ς (Ψ (algebraMap k P c)) = algebraMap R' R'[T;T⁻¹] (ς r) := by
          rw [hr]
          have := tau_C_mul_T ς r 0
          simp only [T_zero, mul_one] at this
          rw [this]; rfl
        rw [h1]; exact Subalgebra.algebraMap_mem _ _
      | add x y _ _ hx hy => rw [map_add, map_add]; exact add_mem hx hy
      | mul x y _ _ hx hy => rw [map_mul, map_mul]; exact mul_mem hx hy
    have hsp : Submodule.span R' (tau ς '' (s : Set _)) ≤
        (Algebra.adjoin R' ((t.image fun p => tau ς (Ψ p) : Finset R'[T;T⁻¹]) :
          Set R'[T;T⁻¹])).toSubmodule := by
      rw [Submodule.span_le]
      rintro _ ⟨h, hh, rfl⟩
      obtain ⟨n, a, ha, rfl⟩ := hs hh
      obtain ⟨p, hp⟩ := (hrange (C a * T n)).2 (by
        intro e
        rw [coeff_C_mul_T]
        split_ifs with h
        · have : n = -e := by omega
          subst this; simpa using ha
        · exact zero_mem _)
      show tau ς (C a * T n) ∈ _
      rw [← hp]
      exact hall p
    exact hsp hFs

end Model

section ChartModel

/-- **Local generators over the chart.** If the ideals `𝒥 e` on a scheme `Z` are the preimages of
the ideals `J_e(K₁, d)` of the model along a morphism `Z ⟶ Spec k[Q][z₁, …, zₙ]`, then over every
affine open `Y ⊆ Z` the algebra of Laurent polynomials with coefficient of `s^{-e}` in `𝒥 e (Y)`
is generated by finitely many of its elements. -/
private theorem exists_gens_comap_model {k Q : Type u} [Field k] [AddCommMonoid Q]
    [IsToricAddMonoid Q] {r : ℕ} (q : Fin r → Q) {d : ℕ} (hd : 0 < d) (n : ℕ)
    {Z : Scheme.{u}} (ϑ : MvPolynomial (Fin n) (AddMonoidAlgebra k Q) →+* Γ(Z, ⊤))
    (𝒥 : ℤ → Z.IdealSheafData)
    (h𝒥 : ∀ e : ℤ, 𝒥 e = (weightedSectionIdeal (Scheme.IdealSheafData.ofIdealTop ((Ideal.span
          (Set.range (fun i : Fin n ↦
              (MvPolynomial.X i : MvPolynomial (Fin n) (AddMonoidAlgebra k Q)) ^ d) ∪
            Set.range fun j ↦ MvPolynomial.C (AddMonoidAlgebra.of' k Q (q j)))).map
          (Scheme.ΓSpecIso (.of (MvPolynomial (Fin n) (AddMonoidAlgebra k Q)))).inv.hom)) d e).comap
        (Z.toSpecΓ ≫ Spec.map (CommRingCat.ofHom ϑ)))
    (Y : Z.affineOpens) :
    ∃ G : Finset Γ(Z, Y)[T;T⁻¹], (∀ g ∈ G, ∀ e : ℤ, g.coeff (-e) ∈ (𝒥 e).ideal Y) ∧
      ∀ F : Γ(Z, Y)[T;T⁻¹], (∀ e : ℤ, F.coeff (-e) ∈ (𝒥 e).ideal Y) →
        F ∈ Algebra.adjoin Γ(Z, Y) (G : Set Γ(Z, Y)[T;T⁻¹]) := by
  classical
  obtain ⟨μ, -, -, -, hrange⟩ :=
    exists_injective_range_eq_weightedReesAlgebra (k := k) (Q := Q) q hd n
  haveI := (isToricAddMonoid_modelMonoid Q q d).1
  haveI : AddMonoid.FG (modelMonoid Q q d) := inferInstance
  haveI hA : Algebra.FiniteType k (AddMonoidAlgebra k (modelMonoid Q q d)) :=
    AddMonoidAlgebra.finiteType_of_fg k _
  haveI : Algebra.FiniteType k
      (MvPolynomial (Fin n) (AddMonoidAlgebra k (modelMonoid Q q d))) := by
    haveI : Algebra.FiniteType (AddMonoidAlgebra k (modelMonoid Q q d))
        (MvPolynomial (Fin n) (AddMonoidAlgebra k (modelMonoid Q q d))) := inferInstance
    exact Algebra.FiniteType.trans hA inferInstance
  let e₁ := (Scheme.ΓSpecIso (.of (MvPolynomial (Fin n) (AddMonoidAlgebra k Q)))).inv.hom
  let Ψ := (tau e₁).comp (μ : MvPolynomial (Fin n) (AddMonoidAlgebra k (modelMonoid Q q d)) →ₐ[k]
    (MvPolynomial (Fin n) (AddMonoidAlgebra k Q))[T;T⁻¹]).toRingHom
  let K₁ : (Spec (.of (MvPolynomial (Fin n) (AddMonoidAlgebra k Q)))).IdealSheafData :=
    Scheme.IdealSheafData.ofIdealTop ((Ideal.span
      (Set.range (fun i : Fin n ↦
          (MvPolynomial.X i : MvPolynomial (Fin n) (AddMonoidAlgebra k Q)) ^ d) ∪
        Set.range fun j ↦ MvPolynomial.C (AddMonoidAlgebra.of' k Q (q j)))).map
      (Scheme.ΓSpecIso (.of (MvPolynomial (Fin n) (AddMonoidAlgebra k Q)))).inv.hom)
  let H : ℤ → Ideal Γ(Spec (.of (MvPolynomial (Fin n) (AddMonoidAlgebra k Q))), ⊤) := fun e =>
    (weightedSectionIdeal K₁ d e).ideal ⟨⊤, isAffineOpen_top _⟩
  have hrange' : ∀ F, F ∈ Set.range Ψ ↔ ∀ e : ℤ, F.coeff (-e) ∈ H e := by
    intro F
    have := Set.ext_iff.1 hrange F
    exact this.trans Iff.rfl
  have hΨk : ∀ c : k, ∃ r : Γ(Spec (.of (MvPolynomial (Fin n) (AddMonoidAlgebra k Q))), ⊤),
      Ψ (algebraMap k (MvPolynomial (Fin n) (AddMonoidAlgebra k (modelMonoid Q q d)))  c) =
        C r := by
    intro c
    refine ⟨e₁ (algebraMap k (MvPolynomial (Fin n) (AddMonoidAlgebra k Q)) c), ?_⟩
    show tau e₁ (μ (algebraMap k _ c)) = _
    rw [μ.commutes]
    have := tau_C_mul_T e₁ (algebraMap k (MvPolynomial (Fin n) (AddMonoidAlgebra k Q)) c) 0
    simp only [T_zero, mul_one] at this
    rw [← this]
    rfl
  let ς := ((Z.toSpecΓ ≫ Spec.map (CommRingCat.ofHom ϑ)).appLE ⊤ Y le_top).hom
  obtain ⟨G, hG1, hG2⟩ := exists_gens_of_range Ψ hΨk H hrange' ς
  have hid : ∀ e, (𝒥 e).ideal Y = (H e).map ς := fun e => by
    rw [h𝒥 e]
    exact Stacks.IdealSheaf.ideal_comap_appLE _ _ ⟨⊤, isAffineOpen_top _⟩ Y le_top
  refine ⟨G, fun g hg e => ?_, fun F hF => hG2 F fun e => ?_⟩
  · rw [hid]; exact hG1 g hg e
  · rw [← hid]; exact hF e

/-- **Local generators at a point of the support of a centre.** -/
private theorem exists_chart_gens {k : Type u} [Field k] {B W : Scheme.{u}}
    {sB : B ⟶ Spec (.of k)} {DB : Mori.Divisor B} {f : W ⟶ B} {DW : W.IdealSheafData}
    {K : W.IdealSheafData} {d : ℕ} (hK : IsToroidalCentre sB DB f DW K d) {w : W}
    (hw : w ∈ K.support) :
    ∃ c : ToroidalChartOverBase sB DB f DW w, ∀ Y : c.U.affineOpens,
      ∃ G : Finset Γ(c.U, Y)[T;T⁻¹],
        (∀ g ∈ G, ∀ e : ℤ, g.coeff (-e) ∈ ((weightedSectionIdeal K d e).comap c.φ).ideal Y) ∧
        ∀ F : Γ(c.U, Y)[T;T⁻¹],
          (∀ e : ℤ, F.coeff (-e) ∈ ((weightedSectionIdeal K d e).comap c.φ).ideal Y) →
          F ∈ Algebra.adjoin Γ(c.U, Y) (G : Set Γ(c.U, Y)[T;T⁻¹]) := by
  obtain ⟨c, n, hn, r, q, -, hadapt⟩ := hK.exists_adapted w hw
  refine ⟨c, fun Y => ?_⟩
  have hch := c.comap_weightedSectionIdeal_eq_comap_model K hK.pos hn q hadapt
  exact exists_gens_comap_model q hK.pos n _ (fun e => (weightedSectionIdeal K d e).comap c.φ)
    hch Y

end ChartModel

section Lft

open CategoryTheory.Limits

variable {k : Type u} [Field k] {B : Scheme.{u}} (sB : B ⟶ Spec (.of k)) (V : B.Opens) {r : ℕ}
  (u : Fin r → Γ(B, V))

/-- The base chart morphism `V ⟶ 𝔸^r`. -/
private noncomputable def baseChartMap :
    V.toScheme ⟶ Spec (CommRingCat.of (AddMonoidAlgebra k (ULift.{u} (Fin r) →₀ ℕ))) :=
  V.toScheme.toSpecΓ ≫ Spec.map (CommRingCat.ofHom
      (MvPolynomial.eval₂Hom ((Scheme.ΓSpecIso (.of k)).inv ≫ (V.ι ≫ sB).appTop).hom
        fun i : ULift.{u} (Fin r) ↦ V.topIso.inv (u i.down)) :
        CommRingCat.of (AddMonoidAlgebra k (ULift.{u} (Fin r) →₀ ℕ)) ⟶ Γ(V.toScheme, ⊤))

/-- The structure morphism `𝔸^r ⟶ Spec k`. -/
private noncomputable abbrev affineSpaceToBase (r : ℕ) :
    Spec (CommRingCat.of (AddMonoidAlgebra k (ULift.{u} (Fin r) →₀ ℕ))) ⟶ Spec (.of k) :=
  Spec.map (CommRingCat.ofHom (algebraMap k (AddMonoidAlgebra k (ULift.{u} (Fin r) →₀ ℕ))))

private theorem baseChartMap_comp : baseChartMap sB V u ≫ affineSpaceToBase r = V.ι ≫ sB := by
  have h1 : (CommRingCat.ofHom (algebraMap k (AddMonoidAlgebra k (ULift.{u} (Fin r) →₀ ℕ)))) ≫
      CommRingCat.ofHom
        (MvPolynomial.eval₂Hom ((Scheme.ΓSpecIso (.of k)).inv ≫ (V.ι ≫ sB).appTop).hom
        fun i : ULift.{u} (Fin r) ↦ V.topIso.inv (u i.down)) =
      (Scheme.ΓSpecIso (.of k)).inv ≫ (V.ι ≫ sB).appTop := by
    ext x
    simp [MvPolynomial.algebraMap_eq]
  dsimp only [baseChartMap, affineSpaceToBase]
  rw [Category.assoc]
  erw [← Spec.map_comp]
  erw [h1]
  rw [Spec.map_comp]
  exact (by
    intro X R s
    rw [← Scheme.toSpecΓ_naturality_assoc]
    simp : ∀ (X : Scheme.{u}) (R : CommRingCat.{u}) (s : X ⟶ Spec R),
      X.toSpecΓ ≫ Spec.map (s.appTop) ≫ Spec.map (Scheme.ΓSpecIso R).inv = s) _ _ _

private theorem locallyOfFiniteType_affineSpaceToBase :
    LocallyOfFiniteType (affineSpaceToBase.{u} (k := k) r) := by
  rw [affineSpaceToBase, HasRingHomProperty.Spec_iff (P := @LocallyOfFiniteType)]
  exact RingHom.finiteType_algebraMap.2 inferInstance

private theorem locallyOfFiniteType_ι_comp {DB : Mori.Divisor B} {b : B}
    (hV : IsBaseChart sB DB b V u) : LocallyOfFiniteType (V.ι ≫ sB) := by
  haveI : Smooth (baseChartMap sB V u) := hV.smooth
  rw [← baseChartMap_comp sB V u]
  haveI h1 : LocallyOfFinitePresentation (baseChartMap sB V u) := inferInstance
  haveI h1' : LocallyOfFiniteType (baseChartMap sB V u) := inferInstance
  haveI h2 := locallyOfFiniteType_affineSpaceToBase.{u} (k := k) (r := r)
  exact locallyOfFiniteType_comp _ _

/-- The source of a toroidal chart is locally of finite type over `k`. -/
private theorem locallyOfFiniteType_chart {W : Scheme.{u}} {DB : Mori.Divisor B} {f : W ⟶ B}
    {DW : W.IdealSheafData} {w : W} (c : ToroidalChartOverBase sB DB f DW w) :
    LocallyOfFiniteType ((c.φ ≫ f) ≫ sB) := by
  haveI := c.etale_ψ
  haveI := locallyOfFiniteType_ι_comp sB c.V c.u c.isBaseChart
  haveI : AddMonoid.FG c.Q := inferInstance
  haveI : LocallyOfFiniteType (Spec.map (CommRingCat.ofHom
      (AddMonoidAlgebra.mapDomainRingHom k c.θ))) := by
    rw [HasRingHomProperty.Spec_iff (P := @LocallyOfFiniteType)]
    refine RingHom.FiniteType.of_comp_finiteType
      (f := algebraMap k (AddMonoidAlgebra k (ULift.{u} (Fin c.r) →₀ ℕ))) ?_
    have : (AddMonoidAlgebra.mapDomainRingHom k c.θ).comp
        (algebraMap k (AddMonoidAlgebra k (ULift.{u} (Fin c.r) →₀ ℕ))) =
        algebraMap k (AddMonoidAlgebra k c.Q) :=
      (AddMonoidAlgebra.mapDomainAlgHom k k c.θ).comp_algebraMap
    show ((AddMonoidAlgebra.mapDomainRingHom k c.θ).comp
        (algebraMap k (AddMonoidAlgebra k (ULift.{u} (Fin c.r) →₀ ℕ)))).FiniteType
    rw [this]
    exact RingHom.finiteType_algebraMap.2 (AddMonoidAlgebra.finiteType_of_fg k c.Q)
  have e := c.pr_comp_ψ
  rw [← e]
  simp only [Category.assoc]
  infer_instance

/-- A log smooth scheme over an SNC base is locally of finite type over the base field. -/
private theorem locallyOfFiniteType_of_logSmooth {W : Scheme.{u}} {DB : Mori.Divisor B}
    {f : W ⟶ B} {DW : W.IdealSheafData} (hW : IsLogSmoothOver sB DB f DW) :
    LocallyOfFiniteType (f ≫ sB) := by
  rw [LocallyOfFiniteType.isEtaleLocalOnSourceAndTarget.iff_forall_exists_etale_neighborhood]
  intro w
  obtain ⟨c⟩ := hW.nonempty_toroidalChartOverBase w
  obtain ⟨x, hx⟩ := c.mem_range
  haveI := c.etale_φ
  refine ⟨c.U, Spec (.of k), c.φ, 𝟙 _, (c.φ ≫ f) ≫ sB, x, c.etale_φ, inferInstance, hx, ?_,
    locallyOfFiniteType_chart sB c⟩
  simp

end Lft

section Local

/-- Where `K` is trivial, so are all the ideals of sections `J_e(K, d)`. -/
private theorem weightedSectionIdeal_ideal_eq_top {Z : Scheme.{u}} (K : Z.IdealSheafData)
    {d : ℕ} (hd : 0 < d) (Y : Z.affineOpens) (hY : K.ideal Y = ⊤) (e : ℤ) :
    (weightedSectionIdeal K d e).ideal Y = ⊤ := by
  obtain ⟨hid, -⟩ := coe_weightedSectionIdeal_ideal_and_exists_subalgebra K hd
  rw [Ideal.eq_top_iff_one]
  have h1 : (1 : Γ(Z, Y)) ∈ ((weightedSectionIdeal K d e).ideal Y : Set Γ(Z, Y)) := by
    rw [hid e Y]
    refine ⟨Polynomial.X - Polynomial.C 1, Polynomial.monic_X_sub_C 1, by simp, fun i => ?_⟩
    have : (K ^ e.toNat).ideal Y = ⊤ := by
      rw [Scheme.IdealSheafData.ideal_pow]
      show K.ideal Y ^ e.toNat = ⊤
      rw [hY, Ideal.top_pow]
    rw [this, Ideal.top_pow]; trivial
  exact h1

/-- A point outside the support of an ideal sheaf has an affine neighbourhood, inside a given
affine open, over which the ideal sheaf is trivial. -/
private theorem exists_affineOpen_ideal_eq_top {Z : Scheme.{u}} (K : Z.IdealSheafData)
    (U : Z.affineOpens) {w : Z} (hwU : w ∈ (U : Z.Opens)) (hw : w ∉ K.support) :
    ∃ Y : Z.affineOpens, w ∈ (Y : Z.Opens) ∧ (Y : Z.Opens) ≤ U ∧ K.ideal Y = ⊤ := by
  have h := mt (Scheme.IdealSheafData.mem_support_iff_of_mem (I := K) hwU).2 hw
  rw [Scheme.mem_zeroLocus_iff] at h
  simp only [not_forall, not_not] at h
  obtain ⟨r, hr, hwr⟩ := h
  refine ⟨Z.affineBasicOpen r, hwr, Z.basicOpen_le r, ?_⟩
  refine Eq.trans (K.map_ideal_basicOpen U r).symm ?_
  have hloc := U.2.isLocalization_basicOpen r
  have hu : IsUnit (algebraMap Γ(Z, (U : Z.Opens)) Γ(Z, Z.basicOpen r) r) :=
    IsLocalization.Away.algebraMap_isUnit r
  have h1 : (algebraMap Γ(Z, (U : Z.Opens)) Γ(Z, Z.basicOpen r) r) ∈
      (K.ideal U).map (Z.presheaf.map (homOfLE (Z.basicOpen_le r)).op).hom :=
    Ideal.mem_map_of_mem _ hr
  exact Ideal.eq_top_of_isUnit_mem _ h1 hu

/-- Every Laurent polynomial is generated by `s` and `s⁻¹`. -/
private theorem mem_adjoin_T {R : Type*} [CommRing R] (F : R[T;T⁻¹]) :
    F ∈ Algebra.adjoin R ({T 1, T (-1)} : Set R[T;T⁻¹]) := by
  have hT : ∀ n : ℤ, (T n : R[T;T⁻¹]) ∈
      Algebra.adjoin R ({T 1, T (-1)} : Set R[T;T⁻¹]) := by
    intro n
    induction n using Int.induction_on with
    | zero => simpa using Subalgebra.one_mem _
    | succ i hi =>
      have : (T ((i : ℤ) + 1) : R[T;T⁻¹]) = T i * T 1 := by rw [T_add]
      rw [this]
      exact mul_mem hi (Algebra.subset_adjoin (by simp))
    | pred i hi =>
      have : (T (-(i : ℤ) - 1) : R[T;T⁻¹]) = T (-i) * T (-1) := by
        rw [← T_add]; congr 1
      rw [this]
      exact mul_mem hi (Algebra.subset_adjoin (by simp))
  induction F using LaurentPolynomial.induction_on' with
  | add p q hp hq => exact add_mem hp hq
  | C_mul_T n a =>
    exact mul_mem (Subalgebra.algebraMap_mem _ a) (hT n)

private theorem isOpenMap_of_etale {X Y : Scheme.{u}} (φ : X ⟶ Y) [Etale φ] :
    IsOpenMap φ.base := by
  haveI : Flat φ := inferInstance
  haveI : LocallyOfFinitePresentation φ := inferInstance
  haveI : UniversallyOpen φ := UniversallyOpen.of_flat φ
  exact φ.isOpenMap

private theorem fromSpec_mem {X : Scheme.{u}} {U : X.Opens} (hU : IsAffineOpen U)
    (p : PrimeSpectrum Γ(X, U)) : hU.fromSpec p ∈ U := by
  have h : hU.fromSpec p ∈ Set.range hU.fromSpec := ⟨p, rfl⟩
  rw [hU.range_fromSpec] at h
  exact h

private theorem primeIdealOf_fromSpec {X : Scheme.{u}} {U : X.Opens} (hU : IsAffineOpen U)
    (p : PrimeSpectrum Γ(X, U)) (hp : hU.fromSpec p ∈ U) :
    hU.primeIdealOf ⟨hU.fromSpec p, hp⟩ = p := by
  exact hU.fromSpec.isOpenEmbedding.injective (hU.fromSpec_primeIdealOf ⟨hU.fromSpec p, hp⟩)

private theorem comap_primeIdealOf {X Y : Scheme.{u}} (φ : X ⟶ Y) {V : Y.Opens} {W : X.Opens}
    (hV : IsAffineOpen V) (hW : IsAffineOpen W) (h : W ≤ φ ⁻¹ᵁ V) (u : W) :
    PrimeSpectrum.comap (φ.appLE V W h).hom (hW.primeIdealOf u) =
      hV.primeIdealOf ⟨φ u, h u.2⟩ := by
  apply hV.fromSpec.isOpenEmbedding.injective
  rw [hV.fromSpec_primeIdealOf]
  calc hV.fromSpec (PrimeSpectrum.comap (φ.appLE V W h).hom (hW.primeIdealOf u))
      = ((Spec.map (φ.appLE V W h)) ≫ hV.fromSpec).base (hW.primeIdealOf u) := rfl
    _ = (hW.fromSpec ≫ φ).base (hW.primeIdealOf u) := by
      rw [IsAffineOpen.SpecMap_appLE_fromSpec φ hV hW h]
    _ = φ (hW.fromSpec (hW.primeIdealOf u)) := rfl
    _ = φ u := by rw [hW.fromSpec_primeIdealOf u]

end Local

end ReesFt

/-- **The Rees algebra of a centre is of finite type.** Let `J = K^{1/d}` be a centre on a log
smooth `B`-scheme `(W, D_W, f)` over an SNC base `(B, D_B)`. For every affine open `U ⊆ W`, the
sections `A(J)(U)` of the Rees algebra form a finitely generated `Γ(W, U)`-subalgebra `A` of
`Γ(W, U)[s, s⁻¹]`; moreover `Spec A → Spec Γ(W, U) → W → B → Spec k` is locally of finite type
and `A` is a noetherian ring. -/
@[mmp "lem_tzn1_cb_rees_finite_type"]
public theorem IsToroidalCentre.exists_fg_subalgebra_eq_weightedReesAlgebra {k : Type u}
    [Field k] {B W : Scheme.{u}} {sB : B ⟶ Spec (.of k)} {DB : Mori.Divisor B} {f : W ⟶ B}
    {DW : W.IdealSheafData} {K : W.IdealSheafData} {d : ℕ} (hB : IsSNCBase sB DB)
    (hW : IsLogSmoothOver sB DB f DW) (hK : IsToroidalCentre sB DB f DW K d)
    (U : W.affineOpens) :
    ∃ A : Subalgebra Γ(W, U) Γ(W, U)[T;T⁻¹],
      Subalgebra.toSubmodule A = weightedReesAlgebra K d U ∧ A.FG ∧
      LocallyOfFiniteType (Spec.map (CommRingCat.ofHom (algebraMap Γ(W, U) A)) ≫
        U.2.fromSpec ≫ f ≫ sB) ∧
      IsNoetherianRing A := by
  classical
  obtain ⟨-, hsub⟩ := coe_weightedSectionIdeal_ideal_and_exists_subalgebra K hK.pos
  obtain ⟨A, hA⟩ := hsub U
  have hAmem : ∀ F, F ∈ A ↔ ∀ e : ℤ, F.coeff (-e) ∈ (weightedSectionIdeal K d e).ideal U := by
    intro F
    rw [← Subalgebra.mem_toSubmodule, hA]
    exact Iff.rfl
  have hloc : ∀ w : (U : Set W), ∃ (Z : Scheme.{u}) (φ : Z ⟶ W) (_ : Etale φ) (Y : Z.affineOpens)
      (_ : (Y : Z.Opens) ≤ φ ⁻¹ᵁ (U : W.Opens)) (y : Z), y ∈ (Y : Z.Opens) ∧ φ y = w.1 ∧
      ∃ G : Finset Γ(Z, Y)[T;T⁻¹],
        (∀ g ∈ G, ∀ e : ℤ, g.coeff (-e) ∈ ((weightedSectionIdeal K d e).comap φ).ideal Y) ∧
        ∀ F : Γ(Z, Y)[T;T⁻¹],
          (∀ e : ℤ, F.coeff (-e) ∈ ((weightedSectionIdeal K d e).comap φ).ideal Y) →
          F ∈ Algebra.adjoin Γ(Z, Y) (G : Set Γ(Z, Y)[T;T⁻¹]) := by
    intro w
    by_cases hws : w.1 ∈ K.support
    · obtain ⟨c, hc⟩ := ReesFt.exists_chart_gens hK hws
      obtain ⟨u, hu⟩ := c.mem_range
      have hu' : u ∈ c.φ ⁻¹ᵁ (U : W.Opens) := by
        show c.φ u ∈ (U : W.Opens)
        rw [hu]; exact w.2
      obtain ⟨C, hC, huC, hCsub⟩ := exists_isAffineOpen_mem_and_subset hu'
      haveI := c.etale_φ
      exact ⟨c.U, c.φ, c.etale_φ, ⟨C, hC⟩, fun y hy => hCsub hy, u, huC, hu, hc ⟨C, hC⟩⟩
    · obtain ⟨Y, hwY, hYU, hYtop⟩ := ReesFt.exists_affineOpen_ideal_eq_top K U w.2 hws
      have htop : ∀ e : ℤ, ((weightedSectionIdeal K d e).comap (𝟙 W)).ideal Y = ⊤ := by
        intro e
        rw [Stacks.IdealSheaf.ideal_comap_appLE (weightedSectionIdeal K d e) (𝟙 W) Y Y
          (le_of_eq rfl)]
        rw [ReesFt.weightedSectionIdeal_ideal_eq_top K hK.pos Y hYtop e]
        exact Ideal.map_top _
      refine ⟨W, 𝟙 W, inferInstance, Y, fun y hy => hYU hy, w.1, hwY, rfl,
        {T 1, T (-1)}, fun g _ e => ?_, fun F _ => ?_⟩
      · rw [htop e]; trivial
      · have : (({T 1, T (-1)} : Finset Γ(W, Y)[T;T⁻¹]) : Set Γ(W, Y)[T;T⁻¹]) =
            ({T 1, T (-1)} : Set Γ(W, Y)[T;T⁻¹]) := by
          rw [Finset.coe_insert, Finset.coe_singleton]
        rw [this]
        exact ReesFt.mem_adjoin_T F
  choose Z φ hφ Y hle y hyY hφy G hG1 hG2 using hloc
  let S : ↥(U : Set W) → Set W := fun w => (φ w).base '' (((Y w).1 : (Z w).Opens) : Set (Z w))
  have hopen : ∀ w, IsOpen (S w) := fun w => by
    haveI := hφ w
    exact ReesFt.isOpenMap_of_etale (φ w) _ (Y w).1.isOpen
  have hcov : (U : Set W) ⊆ ⋃ w, S w := fun x hx =>
    Set.mem_iUnion.2 ⟨⟨x, hx⟩, y ⟨x, hx⟩, hyY ⟨x, hx⟩, hφy ⟨x, hx⟩⟩
  obtain ⟨t, ht⟩ := IsCompact.elim_finite_subcover U.2.isCompact S hopen hcov
  let R' : t → Type u := fun i => Γ(Z i.1, (Y i.1).1)
  letI : ∀ i : t, Algebra Γ(W, (U : W.Opens)) (R' i) := fun i =>
    ((φ i.1).appLE U (Y i.1).1 (hle i.1)).hom.toAlgebra
  haveI : ∀ i : t, Algebra.Etale Γ(W, (U : W.Opens)) (R' i) := fun i => by
    haveI := hφ i.1
    exact RingHom.Etale.toAlgebra
      (HasRingHomProperty.appLE @Etale (φ i.1) inferInstance U (Y i.1) (hle i.1))
  haveI : ∀ i : t, Module.Flat Γ(W, (U : W.Opens)) (R' i) := fun i => inferInstance
  have hcov' : ∀ p : PrimeSpectrum Γ(W, (U : W.Opens)), ∃ i : t,
      p ∈ Set.range (PrimeSpectrum.comap (algebraMap Γ(W, (U : W.Opens)) (R' i))) := by
    intro p
    have hpU : U.2.fromSpec p ∈ (U : W.Opens) := ReesFt.fromSpec_mem U.2 p
    have hx := ht hpU
    simp only [Set.mem_iUnion] at hx
    obtain ⟨i, hi, u', hu'C, hu'φ⟩ := hx
    refine ⟨⟨i, hi⟩, (Y i).2.primeIdealOf ⟨u', hu'C⟩, ?_⟩
    have h1 := ReesFt.comap_primeIdealOf (φ i) U.2 (Y i).2 (hle i) ⟨u', hu'C⟩
    have h2 : U.2.primeIdealOf ⟨φ i u', (hle i) hu'C⟩ = p := by
      have := ReesFt.primeIdealOf_fromSpec U.2 p hpU
      rw [← this]
      congr 1
      exact Subtype.ext hu'φ
    exact h1.trans h2
  have hfg : A.FG := by
    refine ReesFt.fg_of_flat_cover R' (fun e => (weightedSectionIdeal K d e).ideal U) A hAmem
      hcov' (fun i => ?_)
    have hconv : ∀ e : ℤ, ((weightedSectionIdeal K d e).comap (φ i.1)).ideal (Y i.1) =
        ((weightedSectionIdeal K d e).ideal U).map
          (algebraMap Γ(W, (U : W.Opens)) (R' i)) := fun e =>
      Stacks.IdealSheaf.ideal_comap_appLE (weightedSectionIdeal K d e) (φ i.1) U (Y i.1)
        (hle i.1)
    refine ⟨G i.1, fun g hg e => ?_, fun F hF => hG2 i.1 F fun e => ?_⟩
    · rw [← hconv]; exact hG1 i.1 g hg e
    · rw [hconv]; exact hF e
  have hft : Algebra.FiniteType Γ(W, (U : W.Opens)) A := (Subalgebra.fg_iff_finiteType A).1 hfg
  have h1 : LocallyOfFiniteType (Spec.map (CommRingCat.ofHom (algebraMap Γ(W, (U : W.Opens)) A))) := by
    rw [HasRingHomProperty.Spec_iff (P := @LocallyOfFiniteType)]
    exact RingHom.finiteType_algebraMap.2 hft
  haveI := ReesFt.locallyOfFiniteType_of_logSmooth sB hW
  have hUaff : IsAffineOpen (U : W.Opens) := U.2
  haveI : LocallyOfFiniteType hUaff.fromSpec := by
    haveI : IsOpenImmersion hUaff.fromSpec := inferInstance
    infer_instance
  haveI : LocallyOfFiniteType (U.2.fromSpec ≫ f ≫ sB) := locallyOfFiniteType_comp _ _
  haveI : LocallyOfFiniteType (Spec.map (CommRingCat.ofHom (algebraMap Γ(W, (U : W.Opens)) A)) ≫
      U.2.fromSpec ≫ f ≫ sB) := locallyOfFiniteType_comp _ _
  refine ⟨A, hA, hfg, inferInstance, ?_⟩
  haveI : IsLocallyNoetherian (Spec (CommRingCat.of k)) := inferInstance
  have hN : IsLocallyNoetherian (Spec (CommRingCat.of A)) :=
    LocallyOfFiniteType.isLocallyNoetherian (Spec.map (CommRingCat.ofHom
      (algebraMap Γ(W, (U : W.Opens)) A)) ≫ U.2.fromSpec ≫ f ≫ sB)
  exact (isLocallyNoetherian_Spec (R := CommRingCat.of A)).1 hN

end MMP

end
