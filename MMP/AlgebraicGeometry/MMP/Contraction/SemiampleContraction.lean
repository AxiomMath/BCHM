module
public import MMP.AlgebraicGeometry.Positivity.Ample.SemiampleOver
public import MMP.AlgebraicGeometry.Variety.ProjectiveOverProjective
public import MMP.AlgebraicGeometry.Divisor.RCartierPullbackComp
public import MMP.AlgebraicGeometry.Divisor.DominantCartierPullbackSheaf
public import MMP.AlgebraicGeometry.Positivity.RelativeAmpleOperations

/-!
# The contraction defined by a semiample divisor

Let `π : X ⟶ U` be a morphism of normal projective varieties over a field `k` and `D` an
`ℝ`-divisor on `X` which is semiample over `U`. Then `D` is, up to `ℝ`-linear equivalence over
`U`, the pull-back of a divisor ample over `U` along a *contraction*: there are a normal
projective variety `Z`, a morphism `π_Z : Z ⟶ U`, a contraction `h : X ⟶ Z` with `π_Z ∘ h = π`
and an `ℝ`-Cartier divisor `H` on `Z` ample over `U` with `D ∼_{ℝ,U} h^*H`.

The semiampleness of `D` gives a dominant `f : X ⟶ Y` over `U` and a divisor `H_Y` ample over
`U` with `D ∼_{ℝ,U} f^*H_Y`. The Stein factorization `f = g ∘ h` of `f` has `h` a contraction
and `g` finite; the divisor `H = g^*H_Y` is then ample over `U`, and `h^*H = f^*H_Y`.

## Main results

* `Mori.RDivisor.IsSemiampleOver.exists_isContraction`: the contraction `h : X ⟶ Z` and the
  divisor `H` on `Z` ample over `U` with `D ∼_{ℝ,U} h^*H`.

## Implementation notes

[BCHM] works over `ℂ`; `Mori.RDivisor.IsSemiampleOver.exists_isContraction` holds over an
arbitrary field `k`. The morphisms `π` and `π_Z` are morphisms of `k`-varieties: they commute with
the structure morphisms to `Spec k`. [BCHM] assumes `D` to be `ℝ`-Cartier;
`Mori.RDivisor.IsSemiampleOver.exists_isContraction` does not, since `D` is `ℝ`-Cartier as soon as
`D ∼_{ℝ,U} f^*H_Y`. The scheme `X` carries the instances `IsLocallyNoetherian`, `CompactSpace` and
`IsNormal` on which `Mori.RDivisor.IsSemiampleOver` depends; the normality, projectivity and
`k`-structure of `Z` are asserted, not assumed. The pull-back `h^*H` is an `ℝ`-divisor `G` with
`Flips.IsRCartierPullback h H G`.

The ampleness of `g^*H_Y` over `U` is proved without twisting by an ample divisor of the base:
for a finite morphism `g : Z ⟶ Y`, a morphism `ψ : Y ⟶ U` and a `ψ`-ample Cartier divisor `A` on
`Y`, the divisor `n g^*A` is `(g ≫ ψ)`-ample for all large `n`, because `𝒪_Z` is `g`-ample.
Hence every positive combination `∑ r_l g^*A_l` is `(g ≫ ψ)`-ample.

## References

* [C. Birkar, P. Cascini, C. Hacon, J. McKernan, *Existence of minimal models for varieties of
  log general type*][BCHM]
-/

@[expose] public section

universe u

open CategoryTheory AlgebraicGeometry Filter

namespace MMP.Mori.RDivisor

open MMP.Flips

section Helpers

variable {X : Scheme.{u}}

variable [IsLocallyNoetherian X] [IsNormal X] [CompactSpace X]

/-- An `f`-ample Cartier divisor is ample over an affine neighbourhood of every point. -/
private theorem isRelativelyAmple_of_isRelativelyAmpleCartier {Z : Scheme.{u}} {f : X ⟶ Z}
    {W : Divisor X} (hW : IsRelativelyAmpleCartier f W) : W.IsRelativelyAmple f hW.1 := by
  obtain ⟨hWc, hamp⟩ := hW
  have := hWc.isInvertibleModule_divisorialSheaf
  intro y
  obtain ⟨V, hV, hyV, -⟩ := exists_isAffineOpen_mem_and_subset (U := ⊤) (Set.mem_univ y)
  exact ⟨V, hV, hyV, hamp V hV⟩

end Helpers

/-- The zero divisor is `g`-ample for a finite morphism `g`. -/
private theorem isRelativelyAmpleCartier_zero_of_isFinite {Z Y : Scheme.{u}}
    [IsLocallyNoetherian Z] [IsNormal Z] [CompactSpace Z] (g : Z ⟶ Y) [IsFinite g] :
    IsRelativelyAmpleCartier g (0 : Divisor Z) := by
  refine ⟨Divisor.isCartier_zero, fun V hV => ?_⟩
  haveI := (Divisor.isCartier_zero (X := Z)).isInvertibleModule_divisorialSheaf
  have h1 : Stacks.RelativeAmple.IsRelativelyAmple g (Stacks.Ample.unitModule Z) := by
    refine (Stacks.RelativeAmple.isRelativelyAmple_unitModule_iff g).mpr fun V hV => ?_
    have : IsAffine (g ⁻¹ᵁ V).toScheme := hV.preimage g
    infer_instance
  have h2 : Stacks.RelativeAmple.IsRelativelyAmple g (Divisor.divisorialSheaf (0 : Divisor Z)) :=
    (Stacks.RelativeVeryAmple.isRelativelyAmple_congr g _ _
      (Divisor.divisorialSheafZeroIso)).symm.mp h1
  exact h2.isAmple_preimage g _ V hV

/-- **Finite pull-backs of relatively ample `ℝ`-divisors are relatively ample.** If `g : Z ⟶ Y` is
a finite dominant morphism of normal integral schemes, `ψ : Y ⟶ S` is quasi-compact with `S`
Noetherian, `H` is `ψ`-ample and `H' = g^*H`, then `H'` is `(g ≫ ψ)`-ample. -/
private theorem isRelativelyAmple_of_isRCartierPullback_of_isFinite
    {Z Y S : Scheme.{u}} [IsNoetherian S]
    [IsIntegral Z] [IsLocallyNoetherian Z] [IsNormal Z] [CompactSpace Z]
    [IsIntegral Y] [IsLocallyNoetherian Y] [IsNormal Y] [CompactSpace Y]
    (g : Z ⟶ Y) [IsFinite g] [IsDominant g] (ψ : Y ⟶ S) [QuasiCompact ψ]
    {H : RDivisor Y} (hH : MMP.Flips.IsRelativelyAmple ψ H) {H' : RDivisor Z}
    (hg : IsRCartierPullback g H H') : MMP.Flips.IsRelativelyAmple (g ≫ ψ) H' := by
  obtain ⟨m, r, L, hm, hr, hL, rfl⟩ := hH
  have hLc : ∀ j, (L j).IsCartier := fun j => (hL j).1
  let M : Fin m → Divisor Z := fun j => (L j).pullback (hLc j)
    (map_componentGenericPoint_notMem_supp_of_isDominant g (L j))
  have hG' : IsRCartierPullback g (∑ j, r j • Divisor.toRDivisor (L j))
      (∑ j, r j • Divisor.toRDivisor (M j)) :=
    ⟨m, r, L, M, hLc, rfl, fun j => ⟨_, Divisor.isPullback_pullback (hLc j) _⟩, rfl⟩
  have hGM := IsRCartierPullback.eq g hg hG'
  have hMiso : ∀ j, (M j).IsCartier ∧ Nonempty ((M j).divisorialSheaf ≅
      (Scheme.Modules.pullback g).obj (L j).divisorialSheaf) := fun j =>
    Divisor.IsCartier.isCartier_pullback_and_nonempty_divisorialSheaf_pullback_iso g (hLc j)
  have hev : ∀ᶠ n : ℕ in atTop, ∀ j, IsRelativelyAmpleCartier (g ≫ ψ) (0 + n • M j) :=
    eventually_all.2 fun j =>
      IsRelativelyAmpleCartier.eventually_add_nsmul_of_iso_pullback
        (isRelativelyAmpleCartier_zero_of_isFinite g) (hL j) (hMiso j).1 (hMiso j).2.some
  obtain ⟨N, hN⟩ := eventually_atTop.1 hev
  have hn : 0 < max N 1 := lt_of_lt_of_le one_pos (le_max_right _ _)
  have hnR : (0 : ℝ) < ((max N 1 : ℕ) : ℝ) := by exact_mod_cast hn
  refine ⟨m, fun j => r j / ((max N 1 : ℕ) : ℝ), fun j => 0 + (max N 1) • M j, hm,
    fun j => div_pos (hr j) hnR, fun j => hN _ (le_max_left _ _) j, ?_⟩
  rw [hGM]
  refine Finset.sum_congr rfl fun j _ => ?_
  beta_reduce
  rw [zero_add, map_nsmul, ← Nat.cast_smul_eq_nsmul ℝ, smul_smul]
  congr 1
  field_simp

/-- The target of a dominant morphism from an irreducible space is irreducible. -/
private theorem irreducibleSpace_of_isDominant {X Y : Scheme.{u}} [IrreducibleSpace X]
    (f : X ⟶ Y) [IsDominant f] : IrreducibleSpace Y := by
  have hd : DenseRange f := IsDominant.denseRange (f := f)
  have hX : IsIrreducible (Set.univ : Set X) := IrreducibleSpace.isIrreducible_univ X
  have h1 : IsIrreducible (f '' Set.univ) := hX.image _ f.continuous.continuousOn
  have h2 := h1.closure
  rw [Set.image_univ, hd.closure_eq] at h2
  exact (irreducibleSpace_def Y).2 h2

/-- **The contraction defined by a semiample divisor.** Let `π : X ⟶ U` be a morphism of normal
projective `k`-varieties and `D` an `ℝ`-divisor on `X` semiample over `U`. Then there are a
normal projective variety `Z`, a morphism `π_Z : Z ⟶ U` of `k`-varieties, a contraction
`h : X ⟶ Z` with `h ≫ π_Z = π`, an `ℝ`-Cartier divisor `H` on `Z` ample over `U` and a pull-back
`G = h^*H` with `D ∼_{ℝ,U} G`. -/
@[mmp "lem_bcv_model_semiample_contraction"]
public theorem IsSemiampleOver.exists_isContraction {k : Type u} [Field k] {X U : Scheme.{u}}
    [IsLocallyNoetherian X] [CompactSpace X] [IsNormal X]
    {sX : X ⟶ Spec (.of k)} {sU : U ⟶ Spec (.of k)} {π : X ⟶ U}
    (hXn : IsNormalVariety k sX) (hXp : IsProjectiveVariety k sX)
    (hUn : IsNormalVariety k sU) (hUp : IsProjectiveVariety k sU) (hπ : π ≫ sU = sX)
    {D : RDivisor X} (hD : IsSemiampleOver π D) :
    ∃ (Z : Scheme.{u}) (_ : IsLocallyNoetherian Z) (_ : CompactSpace Z) (_ : IsNormal Z)
      (sZ : Z ⟶ Spec (.of k)) (πZ : Z ⟶ U) (h : X ⟶ Z) (H : RDivisor Z) (G : RDivisor X),
      IsNormalVariety k sZ ∧ IsProjectiveVariety k sZ ∧ πZ ≫ sU = sZ ∧
        Flips.IsContraction k sZ sX h ∧ h ≫ πZ = π ∧ Flips.IsRelativelyAmple πZ H ∧
        Flips.IsRCartierPullback h H G ∧ RLinearlyEquivalentOver π D G := by
  obtain ⟨Y, hYn, hYc, hYnor, ψ, f, H, G, hψp, hf, hfπ, hamp, hpb, hlin⟩ := hD
  haveI := hYn
  haveI := hYc
  haveI := hYnor
  haveI := hψp
  haveI := hf
  haveI : IsVariety k sX := hXn.1
  haveI : IsVariety k sU := hUn.1
  haveI : IsIntegral X := (hXn.1).toIsIntegral
  haveI : IsIntegral U := (hUn.1).toIsIntegral
  haveI : IsSeparated sU := (hUn.1).toIsSeparated
  haveI : IrreducibleSpace Y := irreducibleSpace_of_isDominant f
  haveI : IsIntegral Y := isIntegral_of_irreducibleSpace_of_isReduced Y
  haveI : IsProper sX := isProper_of_isProjectiveMorphism _ hXp.isProjective
  have hπp : IsProper π := by
    have : IsProper (π ≫ sU) := by rw [hπ]; infer_instance
    exact IsProper.of_comp π sU
  have hfp : IsProper f := by
    have : IsProper (f ≫ ψ) := by rw [hfπ]; exact hπp
    exact IsProper.of_comp f ψ
  haveI := hfp
  haveI : IsVariety k (ψ ≫ sU) := by
    rw [MMP.Mori.isVariety_iff]
    exact ⟨inferInstance, inferInstance, inferInstance, inferInstance⟩
  obtain ⟨m, r, A, hm1, hr, hAamp, hHeq⟩ := id hamp
  have hψproj : IsProjective ψ :=
    MMP.isProjective_of_isProper_of_divisor_isRelativelyAmple k (ψ ≫ sU) sU ψ rfl
      (A ⟨0, hm1⟩) (hAamp _).1 (isRelativelyAmple_of_isRelativelyAmpleCartier (hAamp _))
  have hYp : IsProjectiveVariety k (ψ ≫ sU) := IsProjectiveVariety.of_isProjective hUp hψproj rfl
  obtain ⟨Z, h, g, ⟨hS⟩, hhP, hhS, hhiso, -, hgF, hZvar, hZproj, hZnorm, -, -⟩ :=
    MMP.Resolution.Bridges.exists_steinFactorization_of_isVariety sX (ψ ≫ sU) f
      (by rw [← Category.assoc, hfπ, hπ])
  have hcomp : h ≫ g = f := hS.comp
  haveI : IsNormal Z := hZnorm hXn.2
  haveI : IsLocallyNoetherian Z := LocallyOfFiniteType.isLocallyNoetherian (g ≫ ψ ≫ sU)
  haveI : CompactSpace Z := QuasiCompact.compactSpace_of_compactSpace (g ≫ ψ ≫ sU)
  haveI : IsIntegral Z := hZvar.toIsIntegral
  haveI : IsFinite g := hgF
  haveI : Surjective h := hhS
  haveI : IsDominant g := ⟨(IsDominant.denseRange (f := f)).mono (by
    rintro _ ⟨x, rfl⟩
    exact ⟨h x, by rw [← hcomp]; rfl⟩)⟩
  haveI : IsNoetherian U := by
    have : IsLocallyNoetherian U := LocallyOfFiniteType.isLocallyNoetherian sU
    have : CompactSpace U := QuasiCompact.compactSpace_of_compactSpace sU
    exact ⟨⟩
  have hHc : IsCartierCombination H := by
    obtain ⟨m, r, L, L', hLc, rfl, -, -⟩ := hpb
    exact ⟨m, r, L, hLc, rfl⟩
  obtain ⟨HZ, hHZ, -⟩ := existsUnique_isRCartierPullback g hHc
  refine ⟨Z, inferInstance, inferInstance, inferInstance, g ≫ ψ ≫ sU, g ≫ ψ, h, HZ, G,
    ⟨hZvar, hZnorm hXn.2⟩, hZproj hYp.isProjective, Category.assoc _ _ _,
    ⟨hZvar, hXn.1, by rw [← Category.assoc, ← Category.assoc, hcomp, hfπ, hπ], hhP, hhiso⟩,
    by rw [← Category.assoc, hcomp, hfπ],
    isRelativelyAmple_of_isRCartierPullback_of_isFinite g ψ hamp hHZ,
    (IsRCartierPullback.comp_iff hHZ).1 (by rw [hcomp]; exact hpb), hlin⟩

end MMP.Mori.RDivisor

end
