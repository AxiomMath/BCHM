module

public import MMP.AlgebraicGeometry.Positivity.RelativeAmpleOperations

/-!
# Twisting a relatively ample divisor by divisors pulled back from the base

Let `f : Z ⟶ V` be a morphism from a quasi-compact, locally Noetherian normal scheme. A Cartier
divisor `M` on `Z` whose divisorial sheaf is the pull-back `f^*N` of an invertible module `N` on
`V` is trivial over the preimage of every open of `V` on which `N` is trivial, so it does not
affect relative ampleness: if `A` is an `f`-ample Cartier divisor, then `A + zM` is `f`-ample for
every integer `z`. Writing an `f`-ample `ℝ`-divisor as a positive combination `∑ aₖ Aₖ` of
`f`-ample Cartier divisors and `aₖ Aₖ + s M = (aₖ - t) Aₖ + t (Aₖ + zM)` with `t z = s` and
`0 < t < aₖ`, the same holds for real multiples of `M` added to an `f`-ample `ℝ`-divisor.

## Main results

* `MMP.Flips.IsRelativelyAmpleCartier.add_zsmul_of_iso_pullback`: `A + zM` is `f`-ample.
* `MMP.Flips.IsRelativelyAmple.add_smul_of_iso_pullback`: `H + sM` is `f`-ample for an `f`-ample
  `ℝ`-divisor `H` and a real `s`.
* `MMP.Flips.IsRelativelyAmple.add_sum_smul_of_iso_pullback`: `H + ∑ sⱼ Mⱼ` is `f`-ample for
  finitely many such `Mⱼ`.

## Implementation notes

`f`-ampleness of a Cartier divisor is checked over a cover of `V` by affine opens `V'` on which
`N` is trivial (`Stacks.RelativeAmpleLocalOnBase.isRelativelyAmple_of_forall_exists_isAmple`).
Over `f⁻¹(V')` the sheaf `𝒪_Z(zM)` is trivial, so `𝒪_Z(A + zM)` and `𝒪_Z(A)` have isomorphic
restrictions there. No hypothesis on `V` or on `f` is needed: quasi-compactness of `f` follows
from the `f`-ampleness of `A`.
-/

public noncomputable section

universe u

open CategoryTheory AlgebraicGeometry RingedSpaceModuleAdjunction

namespace MMP.Flips

open MMP.Mori

variable {Z V : Scheme.{u}} [IsLocallyNoetherian Z] [IsNormal Z] [CompactSpace Z]

/-- `B` becomes trivial on restriction to the open `W`. -/
private def IsTrivialOn (B : Z.Modules) (W : Z.Opens) : Prop :=
  Nonempty ((modulePullback W.ι.toLRSHom.toShHom).obj B ≅ Stacks.Ample.unitModule W)

/-- `𝒪_Z(D) ⊗ 𝒪_Z(D') ≅ 𝒪_Z(D + D')` in the spelling `tensorModules`. -/
private def tensorIsoAdd {D D' : Divisor Z} (hD : D.IsCartier) (hD' : D'.IsCartier) :
    Stacks.RelativeVeryAmple.tensorModules Z D.divisorialSheaf D'.divisorialSheaf ≅
      (D + D').divisorialSheaf :=
  (Stacks.AmplePullbackPart1.tensorIsoTensorModules Z _ _).symm ≪≫
    Stacks.TensorSheafSpellingIso.monoidalTensorIso Z _ _ ≪≫ hD.divisorialSheafTensorIso hD'

/-- `𝒪_Z(0)` is trivial on every open. -/
private theorem isTrivialOn_zero (W : Z.Opens) :
    IsTrivialOn (0 : Divisor Z).divisorialSheaf W :=
  ⟨Stacks.AmplePullback.modulePullbackIsoUnitModule W.ι _ Divisor.divisorialSheafZeroIso⟩

/-- If `𝒪_Z(D)` and `𝒪_Z(D')` are trivial on `W`, so is `𝒪_Z(D + D')`. -/
private theorem isTrivialOn_add {D D' : Divisor Z} (hD : D.IsCartier) (hD' : D'.IsCartier)
    {W : Z.Opens} (h : IsTrivialOn D.divisorialSheaf W) (h' : IsTrivialOn D'.divisorialSheaf W) :
    IsTrivialOn (D + D').divisorialSheaf W := by
  obtain ⟨e⟩ := h
  obtain ⟨e'⟩ := h'
  exact ⟨(modulePullback W.ι.toLRSHom.toShHom).mapIso (tensorIsoAdd hD hD').symm ≪≫
    Stacks.RelativeVeryAmple.pullbackTensorModulesIso W.ι _ _ ≪≫
    Stacks.RelativeVeryAmple.tensorModulesMapIso W e e' ≪≫
    Stacks.TensorSheafSpellingIso.tensorModulesRightUnitor W _⟩

/-- If `𝒪_Z(D)` is trivial on `W`, so is `𝒪_Z(-D)`. -/
private theorem isTrivialOn_neg {D : Divisor Z} (hD : D.IsCartier) {W : Z.Opens}
    (h : IsTrivialOn D.divisorialSheaf W) : IsTrivialOn (-D).divisorialSheaf W := by
  obtain ⟨e⟩ := h
  exact ⟨(Stacks.TensorSheafSpellingIso.tensorModulesRightUnitor W _).symm ≪≫
    Stacks.RelativeVeryAmple.tensorModulesMapIso W (Iso.refl _) e.symm ≪≫
    (Stacks.RelativeVeryAmple.pullbackTensorModulesIso W.ι _ _).symm ≪≫
    Stacks.AmplePullback.modulePullbackIsoUnitModule W.ι _
      (tensorIsoAdd hD.neg hD ≪≫ eqToIso (congrArg Divisor.divisorialSheaf (neg_add_cancel D)) ≪≫
        Divisor.divisorialSheafZeroIso)⟩

/-- If `𝒪_Z(M)` is trivial on `W`, so is `𝒪_Z(zM)` for every integer `z`. -/
private theorem isTrivialOn_zsmul {M : Divisor Z} (hM : M.IsCartier) {W : Z.Opens}
    (h : IsTrivialOn M.divisorialSheaf W) (z : ℤ) : IsTrivialOn (z • M).divisorialSheaf W := by
  induction z using Int.induction_on with
  | zero => simpa using isTrivialOn_zero W
  | succ n ih =>
    rw [add_smul, one_smul]
    exact isTrivialOn_add (hM.zsmul n) hM ih h
  | pred n ih =>
    rw [sub_smul, one_smul, sub_eq_add_neg]
    exact isTrivialOn_add (hM.zsmul _) hM.neg ih (isTrivialOn_neg hM h)

/-- A trivialization of `N` over `V'`, given in the spelling `Scheme.Modules.pullback`, read in the
ringed-space spelling `modulePullback`. -/
private def modulePullbackOpensIsoUnit (N : V.Modules) (V' : V.Opens)
    (e : (Scheme.Modules.pullback V'.ι).obj N ≅ SheafOfModules.unit V'.toScheme.ringCatSheaf) :
    (modulePullback V'.ι.toLRSHom.toShHom).obj N ≅ Stacks.Ample.unitModule V' :=
  (Adjunction.leftAdjointUniq
      (modulePullbackPushforwardAdjunction V'.ι.toLRSHom.toShHom)
      (Scheme.Modules.pullbackPushforwardAdjunction V'.ι)).app N ≪≫ e

/-- If `N` is trivial over `V'`, then `f^*N` is trivial over `f⁻¹(V')`. -/
private def modulePullbackPreimageIsoUnit (f : Z ⟶ V) (N : V.Modules) (V' : V.Opens)
    (e' : (modulePullback V'.ι.toLRSHom.toShHom).obj N ≅ Stacks.Ample.unitModule V') :
    (modulePullback (f ⁻¹ᵁ V').ι.toLRSHom.toShHom).obj
      ((modulePullback f.toLRSHom.toShHom).obj N) ≅ Stacks.Ample.unitModule (f ⁻¹ᵁ V') :=
  (((Stacks.PullbackPseudofunctor.modulePullbackCompIso f.toLRSHom.toShHom
        (f ⁻¹ᵁ V').ι.toLRSHom.toShHom).app N).symm :
      (modulePullback (f ⁻¹ᵁ V').ι.toLRSHom.toShHom).obj
          ((modulePullback f.toLRSHom.toShHom).obj N) ≅
        (modulePullback ((f ⁻¹ᵁ V').ι ≫ f).toLRSHom.toShHom).obj N) ≪≫
    (eqToIso (by rw [morphismRestrict_ι]) :
      (modulePullback ((f ⁻¹ᵁ V').ι ≫ f).toLRSHom.toShHom).obj N ≅
        (modulePullback ((f ∣_ V') ≫ V'.ι).toLRSHom.toShHom).obj N) ≪≫
    ((Stacks.PullbackPseudofunctor.modulePullbackCompIso V'.ι.toLRSHom.toShHom
        (f ∣_ V').toLRSHom.toShHom).app N :
      (modulePullback ((f ∣_ V') ≫ V'.ι).toLRSHom.toShHom).obj N ≅
        (modulePullback (f ∣_ V').toLRSHom.toShHom).obj
          ((modulePullback V'.ι.toLRSHom.toShHom).obj N)) ≪≫
    Stacks.AmplePullback.modulePullbackIsoUnitModule (f ∣_ V') _ e'

/-- A module isomorphic to a pull-back of `N` is trivial over the preimage of an open on which
`N` is trivial. -/
private theorem isTrivialOn_preimage (f : Z ⟶ V) {B : Z.Modules} (N : V.Modules)
    (e : B ≅ (Scheme.Modules.pullback f).obj N) (V' : V.Opens)
    (e' : (Scheme.Modules.pullback V'.ι).obj N ≅ SheafOfModules.unit V'.toScheme.ringCatSheaf) :
    IsTrivialOn B (f ⁻¹ᵁ V') :=
  ⟨(modulePullback (f ⁻¹ᵁ V').ι.toLRSHom.toShHom).mapIso
      (e ≪≫ ((Adjunction.leftAdjointUniq
        (modulePullbackPushforwardAdjunction f.toLRSHom.toShHom)
        (Scheme.Modules.pullbackPushforwardAdjunction f)).app N).symm) ≪≫
    modulePullbackPreimageIsoUnit f N V' (modulePullbackOpensIsoUnit N V' e')⟩

/-- **A Cartier divisor twisted by a pull-back from the base stays relatively ample.** If `A` is
an `f`-ample Cartier divisor and `M` a Cartier divisor with `𝒪_Z(M) ≅ f^*N` for an invertible
module `N` on `V`, then `A + z M` is `f`-ample for every integer `z`. -/
theorem IsRelativelyAmpleCartier.add_zsmul_of_iso_pullback {f : Z ⟶ V} {A M : Divisor Z}
    (hA : IsRelativelyAmpleCartier f A) (hM : M.IsCartier) (N : V.Modules)
    [Stacks.Ample.IsInvertibleModule V N]
    (e : M.divisorialSheaf ≅ (Scheme.Modules.pullback f).obj N) (z : ℤ) :
    IsRelativelyAmpleCartier f (A + z • M) := by
  obtain ⟨hAc, hAamp⟩ := hA
  have hzc : (z • M).IsCartier := hM.zsmul z
  have hAzc : (A + z • M).IsCartier := hAc.add hzc
  haveI := hAc.isInvertibleModule_divisorialSheaf
  haveI := hAzc.isInvertibleModule_divisorialSheaf
  haveI : QuasiCompact f := quasiCompact_iff_forall_isAffineOpen.mpr fun U hU =>
    isCompact_iff_compactSpace.mpr (hAamp U hU).1
  refine ⟨hAzc, (Stacks.RelativeAmpleLocalOnBase.isRelativelyAmple_of_forall_exists_isAmple f _
    inferInstance fun x => ?_).2⟩
  obtain ⟨V', hV', hxV', -, ⟨e'⟩⟩ :=
    @Stacks.Modules.exists_affineOpen_pullback_iso_unit_of_isInvertible _ N ‹_› ⊤ x trivial
  refine ⟨V', hV', hxV', ?_⟩
  obtain ⟨ez⟩ := isTrivialOn_zsmul hM (isTrivialOn_preimage f N e V' e') z
  exact (Stacks.RelativeVeryAmple.isAmple_congr _ _
    ((modulePullback (f ⁻¹ᵁ V').ι.toLRSHom.toShHom).mapIso (tensorIsoAdd hAc hzc).symm ≪≫
      Stacks.RelativeVeryAmple.pullbackTensorModulesIso (f ⁻¹ᵁ V').ι _ _ ≪≫
      Stacks.RelativeVeryAmple.tensorModulesMapIso (f ⁻¹ᵁ V') (Iso.refl _) ez ≪≫
      Stacks.TensorSheafSpellingIso.tensorModulesRightUnitor (f ⁻¹ᵁ V') _)).mpr (hAamp V' hV')

/-- `a A + s M` is `f`-ample for an `f`-ample Cartier divisor `A`, a real `a > 0`, a real `s` and a
Cartier divisor `M` with `𝒪_Z(M) ≅ f^*N`: writing `s M = t (z M)` for an integer `z` and a small
`t > 0`, one has `a A + s M = (a - t) A + t (A + z M)`. -/
private theorem isRelativelyAmple_smul_add_smul {f : Z ⟶ V} {A M : Divisor Z}
    (hA : IsRelativelyAmpleCartier f A) (hM : M.IsCartier) (N : V.Modules)
    [Stacks.Ample.IsInvertibleModule V N]
    (e : M.divisorialSheaf ≅ (Scheme.Modules.pullback f).obj N) {a : ℝ} (ha : 0 < a) (s : ℝ) :
    IsRelativelyAmple f (a • Divisor.toRDivisor A + s • Divisor.toRDivisor M) := by
  rcases eq_or_ne s 0 with rfl | hs
  · simpa using hA.isRelativelyAmple_toRDivisor.smul ha
  obtain ⟨n, hn⟩ := exists_nat_gt (|s| / a)
  have hs' : 0 < |s| := abs_pos.mpr hs
  have hn0 : (0 : ℝ) < n := lt_trans (div_pos hs' ha) hn
  have hsn : |s| < a * n := by rwa [div_lt_iff₀ ha, mul_comm] at hn
  set t : ℝ := |s| / n with ht
  have ht0 : 0 < t := div_pos hs' hn0
  have hta : t < a := by rw [ht, div_lt_iff₀ hn0]; linarith
  set z : ℤ := if 0 < s then (n : ℤ) else -(n : ℤ) with hz
  have hts : t * (z : ℝ) = s := by
    rw [hz, ht]
    split_ifs with h
    · rw [abs_of_pos h]; push_cast; field_simp
    · rw [abs_of_neg (not_lt.mp h |>.lt_of_ne hs)]; push_cast; field_simp
  have key : a • Divisor.toRDivisor A + s • Divisor.toRDivisor M =
      (a - t) • Divisor.toRDivisor A + t • Divisor.toRDivisor (A + z • M) := by
    have h1 : s • Divisor.toRDivisor M = t • (z • Divisor.toRDivisor M) := by
      rw [← hts, mul_smul, Int.cast_smul_eq_zsmul]
    rw [map_add, map_zsmul, h1, smul_add, sub_smul]
    abel
  rw [key]
  exact (hA.isRelativelyAmple_toRDivisor.smul (sub_pos.mpr hta)).add
    ((hA.add_zsmul_of_iso_pullback hM N e z).isRelativelyAmple_toRDivisor.smul ht0)

/-- Adding a real multiple of a Cartier divisor `M` with `𝒪_Z(M) ≅ f^*N` to an `f`-ample
`ℝ`-divisor gives an `f`-ample `ℝ`-divisor. -/
theorem IsRelativelyAmple.add_smul_of_iso_pullback {f : Z ⟶ V} {H : RDivisor Z}
    (hH : IsRelativelyAmple f H) {M : Divisor Z} (hM : M.IsCartier) (N : V.Modules)
    [Stacks.Ample.IsInvertibleModule V N]
    (e : M.divisorialSheaf ≅ (Scheme.Modules.pullback f).obj N) (s : ℝ) :
    IsRelativelyAmple f (H + s • Divisor.toRDivisor M) := by
  obtain ⟨m, r, L, hm, hr, hL, rfl⟩ := hH
  have hm0 : (m : ℝ) ≠ 0 := by exact_mod_cast (by omega : m ≠ 0)
  have hsum : ∑ j, r j • Divisor.toRDivisor (L j) + s • Divisor.toRDivisor M =
      ∑ j, (r j • Divisor.toRDivisor (L j) + (s / m) • Divisor.toRDivisor M) := by
    rw [Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
      ← Nat.cast_smul_eq_nsmul ℝ, smul_smul, mul_div_cancel₀ _ hm0]
  rw [hsum]
  exact .sum ⟨⟨0, hm⟩, Finset.mem_univ _⟩ fun j _ =>
    isRelativelyAmple_smul_add_smul (hL j) hM N e (hr j) _

/-- Adding real multiples of finitely many Cartier divisors `Mⱼ` with `𝒪_Z(Mⱼ) ≅ f^*Nⱼ` to an
`f`-ample `ℝ`-divisor gives an `f`-ample `ℝ`-divisor. -/
theorem IsRelativelyAmple.add_sum_smul_of_iso_pullback {f : Z ⟶ V} {H : RDivisor Z}
    (hH : IsRelativelyAmple f H) {ι : Type*} (t : Finset ι) (s : ι → ℝ) (M : ι → Divisor Z)
    (hM : ∀ j, (M j).IsCartier) (N : ι → V.Modules)
    [∀ j, Stacks.Ample.IsInvertibleModule V (N j)]
    (e : ∀ j, (M j).divisorialSheaf ≅ (Scheme.Modules.pullback f).obj (N j)) :
    IsRelativelyAmple f (H + ∑ j ∈ t, s j • Divisor.toRDivisor (M j)) := by
  classical
  induction t using Finset.induction_on with
  | empty => simpa using hH
  | insert j t hj ih =>
    rw [Finset.sum_insert hj, add_left_comm, add_comm]
    exact ih.add_smul_of_iso_pullback (hM j) (N j) (e j) (s j)

end MMP.Flips
