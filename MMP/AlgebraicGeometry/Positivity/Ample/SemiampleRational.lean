module

public import MMP.Attr
public import MMP.AlgebraicGeometry.Positivity.Ample.QSemiampleOver
public import MMP.AlgebraicGeometry.Positivity.Ample.SemiampleOver
public import MMP.AlgebraicGeometry.Divisor.LinearSystem.RationalCoefficientSystem
public import MMP.AlgebraicGeometry.Positivity.RelativeAmpleEmbedding
public import MMP.AlgebraicGeometry.MMP.Fourfold.GoodModelFixedParts
public import MMP.AlgebraicGeometry.MMP.Abundance.ComplementedNefThreefold
public import MMP.AlgebraicGeometry.Singularities.GenericSurfacePlaces

/-!
# Semiample `ℚ`-divisors are `ℚ`-semiample

Let `π : X ⟶ U` be a morphism from a normal variety `X` to a variety `U`, and let `D` be a
`ℚ`-divisor on `X` which, viewed as an `ℝ`-divisor, is semiample over `U`: there are a dominant
morphism `f : X ⟶ Y` and a proper morphism `Y ⟶ U` with `π` as composite, and a relatively ample
`ℝ`-Cartier divisor `H` on `Y`, such that `D ∼_{ℝ,U} f^* H`. Then `D` is `ℚ`-semiample over `U`:
some positive multiple `mD` is an integral Cartier divisor which is `π`-free.

The divisor `D` can be written as `∑ r_j f^* A_j + ∑ r'_i div φ_i + ∑ s_l L_l` with real
coefficients, where the `A_j` are relatively ample Cartier divisors on `Y`, the `φ_i` are rational
functions on `X`, and the `L_l` are Cartier divisors whose sheaves are pull-backs of invertible
sheaves from `U`. Since `D` is a `ℚ`-divisor, the coefficients can be perturbed to rational ones;
after clearing denominators, `π`-freeness of each summand follows from the local criterion
`Fourfold.isRelativelyFreeDivisor_of_forall_exists`: a large multiple of each `A_j` is free over
`U`, and freeness is preserved by pull-back along the dominant morphism `f`; a multiple of a
principal divisor is free, and so is a multiple of each `L_l`; sums of free Cartier divisors are
free.

## Main results

* `Mori.QDivisor.isQSemiampleOver_of_isSemiampleOver`: a `ℚ`-divisor which is semiample over `U`
  is `ℚ`-semiample over `U`.

## Implementation notes

The theorem is usually stated for a proper morphism `π` of normal varieties and a `ℚ`-Cartier
divisor `D`. Neither the properness of `π` (the morphism `Y ⟶ U` in `Mori.RDivisor.IsSemiampleOver`
is proper) nor the normality of `U` is needed, and the `ℚ`-Cartier property is part of the
conclusion, so in `Mori.QDivisor.isQSemiampleOver_of_isSemiampleOver` the scheme `X` is only a
normal integral quasi-compact locally Noetherian scheme and `U` a variety over a field `k`. Since
`U` is a variety, so is `Y`, and large multiples of relatively ample Cartier divisors on `Y` are
relatively free.

## References

* [C. Birkar, P. Cascini, C. Hacon, J. McKernan, *Existence of minimal models for varieties of
  log general type*][BCHM]
-/

open CategoryTheory AlgebraicGeometry

universe u

namespace MMP.Mori.QDivisor

open MMP.Fourfold

section Helpers

private theorem irreducibleSpace_of_isDominant' {X Y : Scheme.{u}} [IrreducibleSpace X]
    (f : X ⟶ Y) [IsDominant f] : IrreducibleSpace Y := by
  have hd : DenseRange f := IsDominant.denseRange (f := f)
  have hX : IsIrreducible (Set.univ : Set X) := IrreducibleSpace.isIrreducible_univ X
  have h1 : IsIrreducible (f '' Set.univ) := hX.image _ f.continuous.continuousOn
  have h2 := h1.closure
  rw [Set.image_univ, hd.closure_eq] at h2
  exact (irreducibleSpace_def Y).2 h2

variable {X Y Z : Scheme.{u}} [IsLocallyNoetherian X] [IsNormal X]
  [IsLocallyNoetherian Y] [IsNormal Y]

/-- The pull-back of a Cartier divisor `G` has coefficient zero along every prime divisor through
a point of `g⁻¹(Y ∖ Supp G)`. -/
private theorem coeff_eq_zero_of_isPullback' {g : X ⟶ Y} {G : Divisor Y}
    {hB : ∀ C : irreducibleComponents X, g (componentGenericPoint X C) ∉ G.supp} {G' : Divisor X}
    (h : G.IsPullback g hB G') {x : X} (hx : g x ∉ G.supp) (F : MMP.Mori.PrimeDivisor X)
    (hF : x ∈ F.support) : G'.coeff F = 0 := by
  let U : Y.Opens := ⟨(G.supp : Set Y)ᶜ, G.isClosed_supp.isOpen_compl⟩
  have hloc : G.IsLocalEquation U 1 := by
    intro E ⟨y, hyE, hyU⟩
    rw [PrimeDivisor.ord_one]
    by_contra hne
    exact hyU (DivisorWithCoeffs.support_subset_supp hne hyE)
  have hF' : (F.support ∩ g ⁻¹ᵁ U).Nonempty := ⟨x, hF, hx⟩
  rw [h U 1 hloc F hF', pullbackComponent_eq hB hloc _ (mem_pointComponent _) 1 (by simp),
    map_one, PrimeDivisor.ordUnit_one]

/-- The pull-back of a relatively free Cartier divisor along a dominant morphism is relatively
free over the same base. -/
private theorem isRelativelyFreeDivisor_of_isPullback' [IsIntegral X] [IsIntegral Y]
    [CompactSpace X] [CompactSpace Y] (g : X ⟶ Y) [IsDominant g] (f : Y ⟶ Z)
    {M : Divisor Y} (hMc : M.IsCartier)
    {hB : ∀ C : irreducibleComponents X, g (componentGenericPoint X C) ∉ M.supp}
    {M' : Divisor X} (h : M.IsPullback g hB M') (hfree : IsRelativelyFreeDivisor f M) :
    IsRelativelyFreeDivisor (g ≫ f) M' := by
  have hadd : ∀ {T : Scheme.{u}} [IsLocallyNoetherian T] [IsNormal T] [CompactSpace T]
      (N : Divisor T)
      (φ : (RationalFunctions T)ˣ) (P : MMP.Mori.PrimeDivisor T),
      (N + principalDivisor φ).coeff P = N.coeff P + P.ord φ := fun N φ P => by
    rw [DivisorWithCoeffs.coeff_add, coeff_principalDivisor]
  apply isRelativelyFreeDivisor_of_forall_exists
  intro y
  obtain ⟨U, hU, ψ, h1, h2⟩ := exists_coeff_add_ord_eq_zero_of_isRelativelyFree f hMc hfree (g y)
  have hψ := map_componentGenericPoint_notMem_supp_of_isDominant g (principalDivisor ψ)
  have hG := Divisor.IsPullback.add hMc (Divisor.isCartier_principalDivisor ψ)
    (map_componentGenericPoint_notMem_supp_of_isDominant g _) h
    (Divisor.isPullback_principalDivisor ψ hψ)
  refine ⟨U, hU, pullbackRationalFunction g ψ hψ, fun F hF => ?_, fun F hF => ?_⟩
  · rw [← hadd]
    exact coeff_nonneg_of_isPullback_of_isEffectiveOn
      (hMc.add (Divisor.isCartier_principalDivisor ψ)) (V := f ⁻¹ᵁ U)
      (fun P hP => by rw [hadd]; exact h1 P hP) hG F hF
  · rw [← hadd]
    refine coeff_eq_zero_of_isPullback' hG (x := y) ?_ F hF
    intro hmem
    obtain ⟨E, hE, hxE⟩ := DivisorWithCoeffs.mem_supp_iff.mp hmem
    exact hE (by rw [hadd]; exact h2 E hxE)

/-- If all large multiples of a Cartier divisor `A` are relatively free, then so are the large
multiples `(c * n) • A'` of its pull-back `A'` along a dominant morphism. -/
theorem isCartier_and_isRelativelyFreeDivisor_zsmul_of_isPullback [IsIntegral X] [IsIntegral Y]
    [CompactSpace X] [CompactSpace Y] (g : X ⟶ Y) [IsDominant g] (f : Y ⟶ Z)
    {A : Divisor Y} (hAc : A.IsCartier)
    {hB : ∀ C : irreducibleComponents X, g (componentGenericPoint X C) ∉ A.supp}
    {A' : Divisor X} (hA' : A.IsPullback g hB A') {m₀ c : ℕ} {n : ℤ}
    (hm₀ : ∀ m : ℕ, m₀ ≤ m → IsRelativelyFreeDivisor f (m • A)) (hc : m₀ ≤ c) (hn : 0 < n) :
    (((c : ℤ) * n) • A').IsCartier ∧ IsRelativelyFreeDivisor (g ≫ f) (((c : ℤ) * n) • A') := by
  obtain ⟨nj, rfl⟩ := Int.eq_ofNat_of_zero_le hn.le
  have hz : (c : ℤ) * nj = ((c * nj : ℕ) : ℤ) := by push_cast; ring
  rw [hz]
  refine ⟨(isCartier_of_isPullback g hAc hA').zsmul _, ?_⟩
  have hpbz := hA'.zsmul hAc ((c * nj : ℕ) : ℤ)
    (map_componentGenericPoint_notMem_supp_of_isDominant g _)
  have hfreeY : IsRelativelyFreeDivisor f (((c * nj : ℕ) : ℤ) • A) := by
    rw [natCast_zsmul]
    exact hm₀ _ (hc.trans (Nat.le_mul_of_pos_right c (by omega)))
  exact isRelativelyFreeDivisor_of_isPullback' g f (hAc.zsmul _) hpbz hfreeY

/-- An integral multiple of a principal divisor is relatively free over any base: `φ^{-a}` is a
generator everywhere. -/
private theorem isRelativelyFreeDivisor_zsmul_principal [IsIntegral X] [CompactSpace X]
    (f : X ⟶ Z) (a : ℤ) (φ : (RationalFunctions X)ˣ) :
    IsRelativelyFreeDivisor f (a • principalDivisor φ) := by
  apply isRelativelyFreeDivisor_of_forall_exists
  intro x
  have key : ∀ P : MMP.Mori.PrimeDivisor X,
      (a • principalDivisor φ).coeff P + P.ord (φ ^ (-a)) = 0 := fun P => by
    rw [DivisorWithCoeffs.coeff_smul, coeff_principalDivisor, PrimeDivisor.ord_zpow]
    simp
  exact ⟨⊤, trivial, φ ^ (-a), fun P _ => (key P).ge, fun P _ => key P⟩

/-- A divisor which has a local equation over a neighbourhood of every point of the base has all
its integral multiples relatively free. -/
private theorem isRelativelyFreeDivisor_zsmul_of_isLocalEquation [IsIntegral X]
    [CompactSpace X] (f : X ⟶ Z) {L : Divisor X}
    (h : ∀ z : Z, ∃ V : Z.Opens, z ∈ V ∧ ∃ ψ : (RationalFunctions X)ˣ,
      L.IsLocalEquation (f ⁻¹ᵁ V) ψ) (a : ℤ) :
    IsRelativelyFreeDivisor f (a • L) := by
  apply isRelativelyFreeDivisor_of_forall_exists
  intro x
  obtain ⟨V, hV, ψ, hψ⟩ := h (f x)
  have key : ∀ P : MMP.Mori.PrimeDivisor X, (P.support ∩ f ⁻¹ᵁ V).Nonempty →
      (a • L).coeff P + P.ord (ψ ^ (-a)) = 0 := fun P hP => by
    rw [DivisorWithCoeffs.coeff_smul, PrimeDivisor.ord_zpow, hψ P hP]
    simp
  exact ⟨V, hV, ψ ^ (-a), fun P hP => (key P hP).ge,
    fun P hP => key P ⟨x, hP, hV⟩⟩

end Helpers

/-- Large multiples of a relatively ample Cartier divisor `A` over a variety are relatively
free. -/
private theorem exists_forall_ge_isRelativelyFreeDivisor {k : Type u} [Field k] {V U : Scheme.{u}}
    (sV : V ⟶ Spec (.of k)) (sU : U ⟶ Spec (.of k)) [IsIntegral V] [IsIntegral U]
    [IsSeparated sV] [IsSeparated sU] [LocallyOfFiniteType sV] [LocallyOfFiniteType sU]
    [QuasiCompact sV] [QuasiCompact sU] [IsLocallyNoetherian V] [IsNormal V] [CompactSpace V]
    (h : V ⟶ U) [IsProper h] (hh : h ≫ sU = sV) {A : Divisor V}
    (hA : MMP.Flips.IsRelativelyAmpleCartier h A) :
    ∃ m₀ : ℕ, ∀ m : ℕ, m₀ ≤ m → IsRelativelyFreeDivisor h (m • A) := by
  obtain ⟨m₀, hm₀⟩ := Filter.eventually_atTop.1
    (MMP.Flips.IsRelativelyAmpleCartier.eventually_isClosedImmersion_projectiveBundle sV sU h hh
      hA).1
  exact ⟨m₀, fun m hm => (hm₀ m hm).1⟩

/-- Clearing denominators: finitely many rationals have a common positive natural multiple
making all of them integers. -/
theorem exists_pos_nat_mul_eq_int {ι : Type*} [Fintype ι] (y : ι → ℚ) :
    ∃ N : ℕ, 0 < N ∧ ∃ n : ι → ℤ, ∀ i, (N : ℚ) * y i = n i := by
  let N : ℕ := ∏ i, (y i).den
  have hn : ∀ i, ∃ z : ℤ, (N : ℚ) * y i = z := fun i => by
    obtain ⟨c, hc⟩ := Finset.dvd_prod_of_mem (fun i => (y i).den) (Finset.mem_univ i)
    refine ⟨(c : ℤ) * (y i).num, ?_⟩
    have hc' : (N : ℚ) = (y i).den * c := by exact_mod_cast hc
    calc (N : ℚ) * y i = c * (y i * (y i).den) := by rw [hc']; ring
      _ = c * (y i).num := by rw [Rat.mul_den_eq_num]
      _ = (((c : ℤ) * (y i).num : ℤ) : ℚ) := by push_cast; ring
  choose n hn using hn
  exact ⟨N, Finset.prod_pos fun i _ => (y i).den_pos, n, hn⟩

/-- A `ℚ`-divisor which is a rational combination `∑ yᵢ Gᵢ` of divisors, such that suitable
integral multiples of the `Gᵢ` are Cartier and `π`-free, is `ℚ`-semiample over the base. -/
theorem isQSemiampleOver_of_forall_isRelativelyFreeDivisor_zsmul {X U : Scheme.{u}}
    [IsIntegral X] [IsLocallyNoetherian X] [IsNormal X] [CompactSpace X] (π : X ⟶ U)
    {D : QDivisor X} {ι : Type*} [Fintype ι] {G : ι → Divisor X} {y : ι → ℚ}
    (hyD : D = ∑ i, y i • Divisor.toQDivisor (G i)) {N : ℕ} (hN : 0 < N) {n : ι → ℤ}
    (hn : ∀ i, (N : ℚ) * y i = n i) {c : ℕ} (hc : 0 < c)
    (hCF : ∀ i, (((c : ℤ) * n i) • G i).IsCartier ∧
      IsRelativelyFreeDivisor π (((c : ℤ) * n i) • G i)) :
    D.IsQSemiampleOver π := by
  obtain ⟨hcart, hfree⟩ := isRelativelyFreeDivisor_sum π Finset.univ
    (D := fun i => ((c : ℤ) * n i) • G i) (fun i => (hCF i).1) (fun i => (hCF i).2)
  refine ⟨c * N, Nat.mul_pos hc hN, ∑ i, ((c : ℤ) * n i) • G i, ?_, hcart, hfree⟩
  rw [hyD, map_sum, Finset.smul_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [map_zsmul]
  symm
  rw [← Int.cast_smul_eq_zsmul ℚ ((c * N : ℕ) : ℤ), ← Int.cast_smul_eq_zsmul ℚ ((c : ℤ) * n i),
    smul_smul]
  congr 1
  push_cast
  rw [← hn i]
  ring

/-- Let `X` be a normal integral quasi-compact locally Noetherian scheme (e.g. a normal variety),
`U` a variety over a field `k` and `π : X ⟶ U` a morphism. A `ℚ`-divisor `D` on `X` which is
semiample over `U` as an `ℝ`-divisor is `ℚ`-semiample over `U`: some positive multiple of `D` is
a `π`-free Cartier divisor. -/
@[mmp "lem_voc_semiample_rational"]
public theorem isQSemiampleOver_of_isSemiampleOver {k : Type u} [Field k] {X U : Scheme.{u}}
    [IsIntegral X] [IsLocallyNoetherian X] [IsNormal X] [CompactSpace X]
    {sU : U ⟶ Spec (.of k)} (hU : IsVariety k sU) (π : X ⟶ U) {D : QDivisor X}
    (hD : RDivisor.IsSemiampleOver π (QDivisor.toRDivisor D)) :
    D.IsQSemiampleOver π := by
  obtain ⟨Y, hYn, hYc, hYnor, ψ, f, H, G, hψp, hf, hfπ, hamp, hpb, hlin⟩ := hD
  subst hfπ
  haveI := hYn
  haveI := hYc
  haveI := hYnor
  haveI := hψp
  haveI := hf
  haveI : IrreducibleSpace Y := irreducibleSpace_of_isDominant' f
  haveI : IsIntegral Y := isIntegral_of_irreducibleSpace_of_isReduced Y
  haveI : IsIntegral U := hU.toIsIntegral
  haveI : IsSeparated sU := hU.toIsSeparated
  haveI : LocallyOfFiniteType sU := hU.toLocallyOfFiniteType
  haveI : QuasiCompact sU := hU.toQuasiCompact
  obtain ⟨m, r, A, hm1, hr, hAamp, hHeq⟩ := hamp
  obtain ⟨k', l, r', φ, s, L, hL, hEq⟩ := hlin
  have hAc : ∀ j, (A j).IsCartier := fun j => (hAamp j).choose
  have hB : ∀ j, ∀ Z : irreducibleComponents X,
      f (componentGenericPoint X Z) ∉ (A j).supp :=
    fun j => map_componentGenericPoint_notMem_supp_of_isDominant f (A j)
  set A' : Fin m → Divisor X := fun j => (A j).pullback (hAc j) (hB j)
  have hA'pb : ∀ j, (A j).IsPullback f (hB j) (A' j) := fun j =>
    Divisor.isPullback_pullback (hAc j) (hB j)
  have hG : G = ∑ j, r j • Divisor.toRDivisor (A' j) := by
    refine MMP.Flips.IsRCartierPullback.eq f hpb ?_
    rw [hHeq]
    exact isRCartierPullback_sum _ _ _ fun j _ => isRCartierPullback_smul (r j)
      (isRCartierPullback_toRDivisor (hAc j) (hB j) (hA'pb j))
  let Gs : Fin m ⊕ (Fin k' ⊕ Fin l) → Divisor X :=
    Sum.elim A' (Sum.elim (fun i => principalDivisor (φ i)) L)
  let x : Fin m ⊕ (Fin k' ⊕ Fin l) → ℝ := Sum.elim r (Sum.elim r' s)
  have hDsum : QDivisor.toRDivisor D = ∑ i, x i • Divisor.toRDivisor (Gs i) := by
    rw [Fintype.sum_sum_type, Fintype.sum_sum_type]
    simp only [Sum.elim_inl, Sum.elim_inr, x, Gs]
    rw [sub_eq_iff_eq_add'.1 hEq, hG]
  obtain ⟨y, hyD, -, -, hypos⟩ := exists_rat_coeffs_of_toRDivisor_eq_sum D Gs x hDsum one_pos
  have hypos' : ∀ j, 0 < y (Sum.inl j) := fun j => by
    have h := hypos (Sum.inl j) (hr j).ne'
    have h2 : (0 : ℝ) < y (Sum.inl j) := (pos_iff_pos_of_mul_pos h).2 (hr j)
    exact_mod_cast h2
  obtain ⟨N, hNpos, n, hn⟩ := exists_pos_nat_mul_eq_int y
  have hnpos : ∀ j, 0 < n (Sum.inl j) := fun j => by
    have h1 : (0 : ℚ) < n (Sum.inl j) := by
      rw [← hn]
      exact mul_pos (by exact_mod_cast hNpos) (hypos' j)
    exact_mod_cast h1
  have hfreeA : ∀ j, ∃ m₀ : ℕ, ∀ m : ℕ, m₀ ≤ m → IsRelativelyFreeDivisor ψ (m • A j) := fun j =>
    exists_forall_ge_isRelativelyFreeDivisor (ψ ≫ sU) sU ψ rfl (hAamp j)
  choose m₀ hm₀ using hfreeA
  set c : ℕ := Finset.univ.sup m₀ + 1
  have hc : ∀ j, m₀ j ≤ c := fun j =>
    (Finset.le_sup (f := m₀) (Finset.mem_univ j)).trans (Nat.le_succ _)
  have hCF : ∀ i, (((c : ℤ) * n i) • Gs i).IsCartier ∧
      IsRelativelyFreeDivisor (f ≫ ψ) (((c : ℤ) * n i) • Gs i) := by
    rintro (j | i | j)
    · exact isCartier_and_isRelativelyFreeDivisor_zsmul_of_isPullback f ψ (hAc j) (hA'pb j)
        (hm₀ j) (hc j) (hnpos j)
    · exact ⟨(Divisor.isCartier_principalDivisor _).zsmul _,
        isRelativelyFreeDivisor_zsmul_principal _ _ _⟩
    · obtain ⟨hLc, 𝒩, h𝒩, ⟨e⟩⟩ := hL j
      haveI := h𝒩
      exact ⟨hLc.zsmul _, isRelativelyFreeDivisor_zsmul_of_isLocalEquation _
        (fun z => exists_isLocalEquation_preimage_of_iso_pullback (f ≫ ψ) 𝒩 e z) _⟩
  exact isQSemiampleOver_of_forall_isRelativelyFreeDivisor_zsmul (f ≫ ψ) hyD hNpos hn
    (Nat.succ_pos _) hCF

end MMP.Mori.QDivisor
