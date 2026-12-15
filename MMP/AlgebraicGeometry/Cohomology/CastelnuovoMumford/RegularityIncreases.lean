module
public import Mathlib
public import MMP.Attr
public import MMP.AlgebraicGeometry.Cohomology.CastelnuovoMumford.Regularity
public import MMP.AlgebraicGeometry.Divisor.LinearSeries
public import MMP.AlgebraicGeometry.Cohomology.CastelnuovoMumford.FiniteGeneratingSubspace
public import MMP.AlgebraicGeometry.Cohomology.CastelnuovoMumford.KoszulComplex
public import MMP.AlgebraicGeometry.Cohomology.CastelnuovoMumford.KoszulExact
public import MMP.Algebra.Homology.FiniteResolutionDerivedVanishing
public import MMP.AlgebraicGeometry.Cohomology.CastelnuovoMumford.MumfordStepVanishingAux
public import MMP.AlgebraicGeometry.Cohomology.ProperCoherentSections

/-!
# Regularity increases

Let `X` be a quasi-compact scheme over a field `k` and `B` an invertible, globally generated
`𝒪_X`-module. If an `𝒪_X`-module `𝓕` is `m`-regular with respect to `B`, i.e.
`Hⁱ(X, 𝓕 ⊗ B^{⊗(m - i)}) = 0` for all `i > 0`, then it is `n`-regular with respect to `B` for
every `n ≥ m`. By induction it suffices to pass from `m` to `m + 1`. A finite-dimensional
subspace `W ⊆ H⁰(X, B)` generating `B` gives a surjection `W ⊗_k 𝒪_X ⟶ B`. For each `i > 0`,
the Koszul complex of `W ⊗_k 𝒪_X ⟶ B`, tensored with `𝓕 ⊗ B^{⊗(m - i)}`, resolves
`𝓕 ⊗ B^{⊗(m + 1 - i)}` by sums of copies of `𝓕 ⊗ B^{⊗(m - (i + p))}` for `p ≥ 0`, whose
`(i + p)`-th cohomology vanishes by `m`-regularity.

## Main results

* `IsCastelnuovoMumfordRegular.mono`: an `m`-regular `𝒪_X`-module is `n`-regular for every
  `n ≥ m`.

## Implementation notes

Lazarsfeld [lazarsfeld2004] states the monotonicity of regularity for a coherent sheaf on a
complex projective variety and an ample, globally generated line bundle `B`. The proof uses
only that `X` is quasi-compact over a field (so that finitely many sections generate `B`) and
that `B` is invertible and globally generated; ampleness, projectivity and coherence are not
needed, and the base field is arbitrary. Lazarsfeld's statement that `m`-regular implies
`(m + j)`-regular for `j ≥ 0` is formulated as monotonicity in the regularity index.

The dimension shifting along the tensored Koszul complex is carried out for the right derived
functors of an arbitrary additive functor out of `𝒪_X`-modules, and applied to global
sections, whose right derived functors compute `Hⁱ(X, -)`. The integral tensor powers
`tensorZPow B n` in `IsCastelnuovoMumfordRegular` are identified with the tensor powers
`Stacks.Ample.tensorPowModule X B n` of an invertible module.

## References

* [R. Lazarsfeld, *Positivity in algebraic geometry I*][lazarsfeld2004], Thm. 1.8.5(iii)
-/

universe u

open CategoryTheory Limits AlgebraicGeometry MonoidalCategory

namespace MMP.Cohomology

/-! ### Integral tensor powers -/

section TensorPow

variable {X : Scheme.{u}} (B : X.Modules) [Stacks.Ample.IsInvertibleModule X B]

/-- The dual of `B` is the tensor power `B^{⊗ -1}`. -/
private noncomputable def dualSheafIsoTensorPowModuleNegOne :
    Stacks.AlgebraicGeometry.ReflexiveModules.dualSheaf B ≅
      Stacks.Ample.tensorPowModule X B (-1) :=
  Stacks.AlgebraicGeometry.ReflexiveModules.dualSheafIsoOfIso
      (Stacks.Ample.tensorPowModuleOneIso X B) ≪≫
    (Stacks.SheafOfModules.Invertible.tensorInverseIsoDualSheaf X.presheaf
      (Stacks.SheafInternalHom.isSheaf_structureRingPresheaf X) _ _
      (Stacks.Ample.tensorPowModuleAddIso X B 1 (-1) ≪≫
        Stacks.RelativeVeryAmple.tensorPowModuleCongr X B (add_neg_cancel (1 : ℤ)) ≪≫
        Stacks.Ample.tensorPowModuleZeroIso X B)).symm

private theorem nonempty_tensorPow_iso_tensorPowModule_mul (M : X.Modules) (k : ℤ)
    (e : M ≅ Stacks.Ample.tensorPowModule X B k) (n : ℕ) :
    Nonempty (MMP.Intersection.Scheme.Modules.tensorPow M n ≅
      Stacks.Ample.tensorPowModule X B (n * k)) := by
  induction n with
  | zero =>
    exact ⟨(Stacks.Ample.tensorPowModuleZeroIso X B).symm ≪≫
      Stacks.RelativeVeryAmple.tensorPowModuleCongr X B (by simp)⟩
  | succ n ih =>
    obtain ⟨e'⟩ := ih
    exact ⟨(tensorIso e' e : _ ⊗ M ≅ _ ⊗ _) ≪≫ Stacks.Ample.tensorPowModuleAddIso X B _ _ ≪≫
      Stacks.RelativeVeryAmple.tensorPowModuleCongr X B (by push_cast; ring)⟩

/-- The integral tensor power `B^{⊗ k}` is Stacks' `tensorPowModule X B k`. -/
private theorem nonempty_tensorZPow_iso_tensorPowModule (k : ℤ) :
    Nonempty (MMP.Intersection.Scheme.Modules.tensorZPow B k ≅
      Stacks.Ample.tensorPowModule X B k) := by
  cases k with
  | ofNat n =>
    obtain ⟨e⟩ := nonempty_tensorPow_iso_tensorPowModule_mul B B 1
      (Stacks.Ample.tensorPowModuleOneIso X B).symm n
    exact ⟨e ≪≫ Stacks.RelativeVeryAmple.tensorPowModuleCongr X B (by simp)⟩
  | negSucc n =>
    obtain ⟨e⟩ := nonempty_tensorPow_iso_tensorPowModule_mul B
      (Stacks.AlgebraicGeometry.ReflexiveModules.dualSheaf B) (-1)
      (dualSheafIsoTensorPowModuleNegOne B) (n + 1)
    exact ⟨e ≪≫ Stacks.RelativeVeryAmple.tensorPowModuleCongr X B
      (by rw [Int.negSucc_eq]; push_cast; ring)⟩

/-- `𝓕 ⊗ B^{⊗ k}` is the tensor product of `𝓕` with `Stacks.Ample.tensorPowModule X B k`. -/
private theorem nonempty_tensor_tensorZPow_iso (F : X.Modules) (k : ℤ) :
    Nonempty (F ⊗ MMP.Intersection.Scheme.Modules.tensorZPow B k ≅
      Stacks.RelativeVeryAmple.tensorModules X F (Stacks.Ample.tensorPowModule X B k)) := by
  obtain ⟨e⟩ := nonempty_tensorZPow_iso_tensorPowModule B k
  exact ⟨(Stacks.RelativeVeryAmple.tensorModulesMapIso X (Iso.refl F) e :
    Stacks.RelativeVeryAmple.tensorModules X F _ ≅ _)⟩

end TensorPow

/-! ### Dimension shifting along the tensored Koszul complex -/

section Step

open Stacks.RelativeVeryAmple Helpers_lem_wpos_mumford_step_vanishing

variable {X : Scheme.{u}} {ι : Type u} [Fintype ι] [LinearOrder ι]
  (A : X.Modules) [Stacks.Ample.IsInvertibleModule X A]
  (u : SheafOfModules.free (R := X.ringCatSheaf) ι ⟶ A)

private theorem isZero_per_S {D : Type*} [Category D] [Abelian D] (Φ : X.Modules ⥤ D)
    [Φ.Additive] (F : X.Modules) (n : ℤ) (q : ℕ) (S : Finset ι) :
    IsZero ((Φ.rightDerived q).obj
      ((Tf (tensorModules X F (Stacks.Ample.tensorPowModule X A n))).obj
        ((cube A u).obj (OrderDual.toDual S)))) ↔
    IsZero ((Φ.rightDerived q).obj
      (tensorModules X F (Stacks.Ample.tensorPowModule X A (n - S.card)))) := by
  obtain ⟨e⟩ := cube_iso A u S
  obtain ⟨e'⟩ := nonempty_tensor_pow A F _ _ n e
  have e'' : (Tf (tensorModules X F (Stacks.Ample.tensorPowModule X A n))).obj
      ((cube A u).obj (OrderDual.toDual S)) ≅
      tensorModules X F (Stacks.Ample.tensorPowModule X A (n - S.card)) :=
    e' ≪≫ eqToIso (by rw [show -(S.card : ℤ) + n = n - S.card by ring])
  exact ((Φ.rightDerived q).mapIso e'').isZero_iff

private theorem koszul_X (p : ℕ) :
    letI : HasFiniteBiproducts X.Modules := HasFiniteBiproducts.of_hasFiniteProducts
    (MMP.Positivity.koszulComplex A u).X p =
      ⨁ fun S : {S : Finset ι // S.card = p} => (cube A u).obj (OrderDual.toDual S.1) := by
  letI : HasFiniteBiproducts X.Modules := HasFiniteBiproducts.of_hasFiniteProducts
  unfold MMP.Positivity.koszulComplex
  rfl

private theorem isZero_K_iff {D : Type*} [Category D] [Abelian D] (Φ : X.Modules ⥤ D)
    [Φ.Additive] (F : X.Modules) (n : ℤ) (q p : ℕ) :
    IsZero ((Φ.rightDerived q).obj
      ((Tf (tensorModules X F (Stacks.Ample.tensorPowModule X A n))).obj
        ((MMP.Positivity.koszulComplex A u).X p))) ↔
    ∀ S : {S : Finset ι // S.card = p}, IsZero ((Φ.rightDerived q).obj
      (tensorModules X F (Stacks.Ample.tensorPowModule X A (n - S.1.card)))) := by
  letI : HasFiniteBiproducts X.Modules := HasFiniteBiproducts.of_hasFiniteProducts
  letI : HasFiniteBiproducts D := HasFiniteBiproducts.of_hasFiniteProducts
  haveI := additive_Tf (tensorModules X F (Stacks.Ample.tensorPowModule X A n))
  rw [koszul_X A u p]
  have := isZero_obj_biproduct_iff
    (Tf (tensorModules X F (Stacks.Ample.tensorPowModule X A n)) ⋙ Φ.rightDerived q)
    (fun S : {S : Finset ι // S.card = p} => (cube A u).obj (OrderDual.toDual S.1))
  exact this.trans (forall_congr' fun S => isZero_per_S A u Φ F n q S.1)

/-- If `R^q Φ (F ⊗ A^{n - p}) = 0`, then `R^q Φ` vanishes on `K_p(u) ⊗ (F ⊗ A^n)`. -/
private theorem isZero_K_of {D : Type*} [Category D] [Abelian D] (Φ : X.Modules ⥤ D)
    [Φ.Additive] (F : X.Modules) (n : ℤ) (q p : ℕ)
    (h : IsZero ((Φ.rightDerived q).obj
      (tensorModules X F (Stacks.Ample.tensorPowModule X A (n - p))))) :
    IsZero ((Φ.rightDerived q).obj
      ((Tf (tensorModules X F (Stacks.Ample.tensorPowModule X A n))).obj
        ((MMP.Positivity.koszulComplex A u).X p))) := by
  refine (isZero_K_iff A u Φ F n q p).2 fun S => ?_
  rw [S.2]
  exact h

/-- The degree-zero term: `R^q Φ` vanishing on `K_0(u) ⊗ (F ⊗ A^n)` gives it on `F ⊗ A^n`. -/
private theorem isZero_of_K_zero {D : Type*} [Category D] [Abelian D] (Φ : X.Modules ⥤ D)
    [Φ.Additive] (F : X.Modules) (n : ℤ) (q : ℕ)
    (h : IsZero ((Φ.rightDerived q).obj
      ((Tf (tensorModules X F (Stacks.Ample.tensorPowModule X A n))).obj
        ((MMP.Positivity.koszulComplex A u).X 0)))) :
    IsZero ((Φ.rightDerived q).obj
      (tensorModules X F (Stacks.Ample.tensorPowModule X A n))) := by
  have := (isZero_K_iff A u Φ F n q 0).1 h ⟨∅, rfl⟩
  simpa using this

/-- The terms of the Koszul complex vanish above the rank. -/
private theorem isZero_koszul_X_of_lt (p : ℕ) (hp : Fintype.card ι < p) :
    IsZero ((MMP.Positivity.koszulComplex A u).X p) := by
  letI : HasFiniteBiproducts X.Modules := HasFiniteBiproducts.of_hasFiniteProducts
  rw [koszul_X A u p]
  haveI : IsEmpty {S : Finset ι // S.card = p} :=
    ⟨fun S => by have := S.2; have := Finset.card_le_univ S.1; omega⟩
  rw [IsZero.iff_id_eq_zero, ← biproduct.total]
  simp

end Step

section Chain

open Helpers_lem_wpos_mumford_step_vanishing

/-- Dimension shifting along the exact sequence `0 ⟶ G (N + 1) ⟶ G N ⟶ ⋯ ⟶ G 1 ⟶ G 0 ⟶ 0`. -/
private theorem isZero_rightDerived_of_exact_seq {C D : Type*} [Category C] [Category D]
    [Abelian C] [Abelian D] [HasInjectiveResolutions C] (Φ : C ⥤ D) [Φ.Additive]
    (G : ℕ → C) (g : ∀ p, G (p + 1) ⟶ G p) (N : ℕ) (hw : ∀ p, g (p + 1) ≫ g p = 0)
    (hex : ∀ p, p + 2 ≤ N + 1 → (ShortComplex.mk (g (p + 1)) (g p) (hw p)).Exact)
    [Mono (g N)] [Epi (g 0)] (j : ℕ)
    (h : ∀ p, p ≤ N → IsZero ((Φ.rightDerived (j + p)).obj (G (p + 1)))) :
    IsZero ((Φ.rightDerived j).obj (G 0)) := by
  have hS := chain_exact G g (N + 1) hw hex
  haveI : Mono ((chain G g (N + 1)).map' 0 1 (by omega) (by omega)) := by
    have e : (chain G g (N + 1)).map' 0 1 (by omega) (by omega) =
        gStep G g (N + 1 - 0) (N + 1 - (0 + 1)) (by omega) := chain_map G g (N + 1) 0 (by omega)
    rw [e]
    haveI : Mono (g (N + 1 - (0 + 1))) := by
      have : N + 1 - (0 + 1) = N := by omega
      rw [this]; infer_instance
    exact gStep_mono G g _ _ _
  haveI : Epi ((chain G g (N + 1)).map' N (N + 1) (by omega) (by omega)) := by
    have e : (chain G g (N + 1)).map' N (N + 1) (by omega) (by omega) =
        gStep G g (N + 1 - N) (N + 1 - (N + 1)) (by omega) :=
      chain_map G g (N + 1) N (by omega)
    rw [e]
    haveI : Epi (g (N + 1 - (N + 1))) := by
      have : N + 1 - (N + 1) = 0 := by omega
      rw [this]; infer_instance
    exact gStep_epi G g _ _ _
  have key := Functor.isZero_rightDerived_obj_of_exact Φ (chain G g (N + 1)) hS j (fun i => by
    have e : (chain G g (N + 1)).obj (Fin.rev i.succ) = G (i.val + 1) := by
      rw [chain_obj]
      congr 1
      have := i.2
      simp [Fin.val_rev]
      omega
    rw [e]
    exact h i.val (by omega))
  have e : (chain G g (N + 1)).obj (Fin.last (N + 1)) = G 0 := by
    rw [chain_obj]; simp
  rw [e] at key
  exact key

end Chain

section Step'

open Stacks.RelativeVeryAmple Helpers_lem_wpos_mumford_step_vanishing

/-- **Mumford's step for an additive functor.** Let `A` be an invertible `𝒪_X`-module with an
epimorphism `u` onto `A` from a free module of finite rank, `F` an `𝒪_X`-module, `Φ` an additive
functor out of `𝒪_X`-modules and `m : ℤ` with `R^i Φ (F ⊗ A^{m - i}) = 0` for all `i > 0`. Then
`R^i Φ (F ⊗ A^{m + 1 - i}) = 0` for all `i > 0`. -/
private theorem isZero_rightDerived_tensorModules_add_one_sub {X : Scheme.{u}}
    {D : Type*} [Category D] [Abelian D] (Φ : X.Modules ⥤ D) [hΦ : Φ.Additive]
    {ι : Type u} [Finite ι] (A : X.Modules) [Stacks.Ample.IsInvertibleModule X A]
    (u : SheafOfModules.free (R := X.ringCatSheaf) ι ⟶ A) [Epi u]
    (F : X.Modules) (m : ℤ)
    (hF : ∀ i : ℕ, 0 < i → IsZero ((Φ.rightDerived i).obj
      (tensorModules X F (Stacks.Ample.tensorPowModule X A (m - i)))))
    (i : ℕ) (hi : 0 < i) :
    IsZero ((Φ.rightDerived i).obj
      (tensorModules X F (Stacks.Ample.tensorPowModule X A (m + 1 - i)))) := by
  letI : Fintype ι := Fintype.ofFinite ι
  letI : LinearOrder ι := LinearOrder.lift' (Finite.equivFin ι) (Finite.equivFin ι).injective
  letI : HasFiniteBiproducts X.Modules := HasFiniteBiproducts.of_hasFiniteProducts
  set n : ℤ := m + 1 - (i : ℤ) with hn
  set P : X.Modules := tensorModules X F (Stacks.Ample.tensorPowModule X A n) with hP
  haveI := additive_Tf P
  obtain ⟨hex, hepi⟩ := MMP.Positivity.koszulComplex_tensor_exact A u P
  set N := Fintype.card ι with hN
  have hw : ∀ p, (Tf P).map ((MMP.Positivity.koszulComplex A u).d (p + 2) (p + 1)) ≫
      (Tf P).map ((MMP.Positivity.koszulComplex A u).d (p + 1) p) = 0 :=
    fun p => (hex p).toIsComplex.zero 0
  haveI : Mono ((Tf P).map ((MMP.Positivity.koszulComplex A u).d (N + 1) N)) :=
    (((Tf P).map_isZero (isZero_koszul_X_of_lt A u (N + 1) (by omega)))).mono _
  haveI : Epi ((Tf P).map ((MMP.Positivity.koszulComplex A u).d (0 + 1) 0)) := hepi
  have key := isZero_rightDerived_of_exact_seq Φ
    (fun p => (Tf P).obj ((MMP.Positivity.koszulComplex A u).X p))
    (fun p => (Tf P).map ((MMP.Positivity.koszulComplex A u).d (p + 1) p)) N
    (fun p => hw p) (fun p hp => (hex p).exact 0) i (fun p hp => by
      have h1 := hF (i + p) (by omega)
      refine isZero_K_of A u Φ F n (i + p) (p + 1) ?_
      have e : n - ((p + 1 : ℕ) : ℤ) = m - ((i + p : ℕ) : ℤ) := by
        rw [hn]; push_cast; ring
      rw [e]
      exact h1)
  exact isZero_of_K_zero A u Φ F n i key

end Step'

/-- **Regularity increases** (Lazarsfeld, Thm. 1.8.5(iii)). Let `X` be a quasi-compact scheme
over a field `k` and `B` an invertible, globally generated `𝒪_X`-module. If `𝓕` is `m`-regular
with respect to `B`, then it is `n`-regular with respect to `B` for every `n ≥ m`. -/
@[mmp "lem_wpos_regularity_increases"]
public theorem IsCastelnuovoMumfordRegular.mono (k : Type u) [Field k] {X : Scheme.{u}}
    [X.Over (Spec (.of k))] [CompactSpace X] {B : X.Modules}
    [Stacks.Ample.IsInvertibleModule X B] (hB : MMP.Intersection.IsGloballyGenerated B)
    {𝓕 : X.Modules} {m n : ℤ} (hF : IsCastelnuovoMumfordRegular B m 𝓕) (hmn : m ≤ n) :
    IsCastelnuovoMumfordRegular B n 𝓕 := by
  classical
  by_cases hX : Nonempty X
  · obtain ⟨V, hV⟩ := MMP.Intersection.IsGloballyGenerated.exists_linearSeries_epi_eval k hB
    haveI := V.finiteDimensional
    haveI := hV
    have hcv : ∀ (j : ℕ) (l : ℤ),
        IsZero (((SheafOfModules.evaluation X.ringCatSheaf (Opposite.op ⊤)).rightDerived j).obj
          (𝓕 ⊗ MMP.Intersection.Scheme.Modules.tensorZPow B l : X.Modules)) ↔
        IsZero (((SheafOfModules.evaluation X.ringCatSheaf (Opposite.op ⊤)).rightDerived j).obj
          (Stacks.RelativeVeryAmple.tensorModules X 𝓕
            (Stacks.Ample.tensorPowModule X B l))) := fun j l => by
      obtain ⟨e⟩ := nonempty_tensor_tensorZPow_iso B 𝓕 l
      exact (((SheafOfModules.evaluation X.ringCatSheaf (Opposite.op ⊤)).rightDerived j).mapIso
        e).isZero_iff
    have hΓ : (SheafOfModules.evaluation X.ringCatSheaf (Opposite.op ⊤)).Additive :=
      AlgebraicGeometry.evaluationAdditive X
    have step : ∀ l : ℤ, IsCastelnuovoMumfordRegular B l 𝓕 →
        IsCastelnuovoMumfordRegular B (l + 1) 𝓕 := fun l hl i hi => by
      refine (hcv i (l + 1 - i)).2 ?_
      exact isZero_rightDerived_tensorModules_add_one_sub (hΦ := hΓ)
        (SheafOfModules.evaluation X.ringCatSheaf (Opposite.op ⊤)) B V.eval 𝓕 l
        (fun i hi => (hcv i (l - i)).1 (hl i hi)) i hi
    have hj : ∀ j : ℕ, IsCastelnuovoMumfordRegular B (m + j) 𝓕 := fun j => by
      induction j with
      | zero => simpa using hF
      | succ j ih =>
        rw [Nat.cast_succ, ← add_assoc]
        exact step _ ih
    obtain ⟨j, rfl⟩ := Int.le.dest hmn
    exact hj j
  · haveI : IsEmpty X := not_nonempty_iff.1 hX
    intro i hi
    have hz : IsZero (𝓕 ⊗ MMP.Intersection.Scheme.Modules.tensorZPow B (n - i) : X.Modules) :=
      Stacks.AlgebraicGeometry.DevissageNoetherian.isZero_of_supp_eq_empty _
        (Set.eq_empty_of_isEmpty _)
    exact Functor.map_isZero _ hz

end MMP.Cohomology
