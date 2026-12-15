module
public import MMP.AlgebraicGeometry.Divisor.LinearSystem.RLinearEquivalenceOver
public import MMP.AlgebraicGeometry.Variety.QuasiProjective
public import MMP.AlgebraicGeometry.Positivity.EffectiveAmpleAvoidingPoints
public import MMP.AlgebraicGeometry.Positivity.RelativeAmpleBasics

/-!
# Effective representatives of a relatively ample divisor avoiding finitely many points

Let `π : X ⟶ U` be a morphism from a normal variety `X` to a normal quasi-projective variety `U`
over a field `k`, let `H` be a `π`-ample `ℝ`-Cartier divisor on `X` and let `Ξ` be a finite set
of points of `X`. Then there is an effective `ℝ`-divisor `E` on `X` with `E ∼_{ℝ,U} H` whose
support is disjoint from `Ξ`.

## Main results

* `IsRelativelyAmple.exists_nonneg_rLinearlyEquivalentOver_disjoint_supp`: a `π`-ample `ℝ`-Cartier
  divisor `H` and a finite set `Ξ` admit an `ℝ`-divisor `E ≥ 0` with `E ∼_{ℝ,U} H` and
  `Ξ ∩ Supp E = ∅`.

## Implementation notes

In [BCHM] the base field is `ℂ` and `π` is projective, whereas
`IsRelativelyAmple.exists_nonneg_rLinearlyEquivalentOver_disjoint_supp` holds over an arbitrary
field `k` and imposes no condition on `π` beyond the `π`-ampleness of `H`. The variety `X` is an
irreducible normal scheme, hence integral; local Noetherianity and quasi-compactness of `X` are
instance arguments because divisors and `∼_{ℝ,U}` are stated under them. Local Noetherianity of `U`
follows from `U` being of finite type over `k`. The set `Ξ` is a `Set X` with `Ξ.Finite`, and
`Ξ ∩ Supp E = ∅` is `Disjoint Ξ E.supp`.

## References

* [C. Birkar, P. Cascini, C. Hacon, J. McKernan, *Existence of minimal models for varieties of
  log general type*][BCHM]
-/

@[expose] public section

universe u

open CategoryTheory AlgebraicGeometry

namespace MMP.Flips

open MMP.Mori

private theorem isIntegral_of_isNormal_of_irreducibleSpace {X : Scheme.{u}} [IsNormal X]
    [IrreducibleSpace X] : IsIntegral X := by
  haveI : ∀ x : X, IsDomain (X.presheaf.stalk x) := IsNormal.stalk_isDomain
  haveI : IsReduced X := isReduced_of_isReduced_stalk X
  exact isIntegral_of_irreducibleSpace_of_isReduced X

/-- An ample Cartier divisor has an effective Cartier representative of a multiple avoiding a
finite set. -/
private theorem exists_isEffective_of_isAmple {X : Scheme.{u}} [IsIntegral X]
    [IsLocallyNoetherian X] [IsNormal X] [CompactSpace X] {A : Divisor X} (hAc : A.IsCartier)
    (hamp : haveI := hAc.isInvertibleModule_divisorialSheaf
      Stacks.Ample.IsAmple X A.divisorialSheaf) {T : Set X} (hT : T.Finite) :
    ∃ m : ℕ, 0 < m ∧ ∃ M : Divisor X, M.IsCartier ∧ M.IsEffective ∧
      M.LinearlyEquivalent (m • A) ∧ Disjoint T M.supp := by
  haveI := hAc.isInvertibleModule_divisorialSheaf
  haveI : QuasiCompact X.toSpecΓ := quasiCompact_of_compactSpace _
  have hrel : IsRelativelyAmpleCartier X.toSpecΓ A := by
    refine ⟨hAc, fun V hV => ?_⟩
    haveI : IsIso (⊤ : X.Opens).ι := by
      rw [← Scheme.topIso_hom]; infer_instance
    have hc : IsCompact (X.toSpecΓ ⁻¹' (V : Set (Spec Γ(X, ⊤)))) :=
      QuasiCompact.isCompact_preimage (f := X.toSpecΓ) V V.isOpen hV.isCompact
    exact Stacks.RelativeAmpleComposition.isAmple_restrict_of_le (le_top) _
      (Stacks.AmpleBridge.isAmple_pullbackModule_of_isIso _ _ hamp)
      (isCompact_iff_compactSpace.1 hc)
  obtain ⟨m, hm, M, hM, hE, hlin, hd⟩ :=
    IsRelativelyAmpleCartier.exists_isEffective_linearlyEquivalent_nsmul_disjoint_supp hrel hT
  exact ⟨m, hm, M, hM.1, hE, hlin, hd⟩

/-- The ringed-space pull-back of a module along `q` is isomorphic to `Scheme.Modules.pullback q`
applied to it. -/
private noncomputable def modulePullbackIsoPullback {X X' : Scheme.{u}} (q : X' ⟶ X)
    (F : X.Modules) :
    (RingedSpaceModuleAdjunction.modulePullback q.toLRSHom.toShHom).obj F ≅
      (Scheme.Modules.pullback q).obj F :=
  (Adjunction.leftAdjointUniq
    (RingedSpaceModuleAdjunction.modulePullbackPushforwardAdjunction q.toLRSHom.toShHom)
    (Scheme.Modules.pullbackPushforwardAdjunction q)).app F

/-- A relatively ample Cartier divisor, twisted by the pull-back of a power of an ample sheaf on
the base, has an effective Cartier multiple avoiding a finite set. -/
private theorem exists_isEffective_of_isRelativelyAmpleCartier {X U : Scheme.{u}} [IsIntegral X]
    [IsLocallyNoetherian X] [IsNormal X] [CompactSpace X] {π : X ⟶ U} (M : U.Modules)
    [Stacks.Ample.IsInvertibleModule U M] (hM : Stacks.Ample.IsAmple U M) {L : Divisor X}
    (hL : IsRelativelyAmpleCartier π L) {T : Set X} (hT : T.Finite) :
    ∃ (m : ℕ) (B E : Divisor X), 0 < m ∧ B.IsCartier ∧
      (∃ 𝒩 : U.Modules, Stacks.Ample.IsInvertibleModule U 𝒩 ∧
        Nonempty (B.divisorialSheaf ≅ (Scheme.Modules.pullback π).obj 𝒩)) ∧
      E.IsCartier ∧ E.IsEffective ∧ Disjoint T E.supp ∧
      ∃ φ : (RationalFunctions X)ˣ, E = m • L + m • B + principalDivisor φ := by
  obtain ⟨hLc, hLa⟩ := hL
  haveI := hLc.isInvertibleModule_divisorialSheaf
  haveI : QuasiCompact π := by
    rw [quasiCompact_iff_forall_isAffineOpen]
    intro V hV
    exact isCompact_iff_compactSpace.2 (hLa V hV).compactSpace
  have hrel : Stacks.RelativeAmple.IsRelativelyAmple π L.divisorialSheaf := ⟨inferInstance, hLa⟩
  obtain ⟨n, hn⟩ := Stacks.AmplePullbackDatum.exists_threshold_isAmple π L.divisorialSheaf M
    hrel hM
  have hamp := hn n le_rfl
  haveI : Stacks.Ample.IsInvertibleModule U (Stacks.Ample.tensorPowModule U M (n : ℤ)) :=
    inferInstance
  haveI : Stacks.Ample.IsInvertibleModule X
      ((Scheme.Modules.pullback π).obj (Stacks.Ample.tensorPowModule U M (n : ℤ))) := inferInstance
  obtain ⟨B, hBc, ⟨eB⟩⟩ := MMP.Mori.exists_isCartier_divisorialSheaf_iso
    ((Scheme.Modules.pullback π).obj (Stacks.Ample.tensorPowModule U M (n : ℤ)))
  haveI := hBc.isInvertibleModule_divisorialSheaf
  have hDc : (L + B).IsCartier := hLc.add hBc
  haveI := hDc.isInvertibleModule_divisorialSheaf
  let e : Stacks.AmplePullbackPart1.tensorPullbackPowModule π L.divisorialSheaf M n ≅
      (L + B).divisorialSheaf :=
    Stacks.RelativeVeryAmple.tensorModulesMapIso X (Iso.refl _)
      (modulePullbackIsoPullback π _ ≪≫ eB.symm) ≪≫ hLc.divisorialSheafTensorIso hBc
  have hDamp : Stacks.Ample.IsAmple X (L + B).divisorialSheaf :=
    (Stacks.RelativeVeryAmple.isAmple_congr _ _ e).mp hamp
  obtain ⟨m, hm, E, hEc, hEeff, ⟨φ, hφ⟩, hEdis⟩ := exists_isEffective_of_isAmple hDc hDamp hT
  refine ⟨m, B, E, hm, hBc, ⟨_, inferInstance, ⟨eB⟩⟩, hEc, hEeff, hEdis, φ, ?_⟩
  rw [sub_eq_iff_eq_add.1 hφ, smul_add]
  abel

/-- **A relatively ample divisor has an effective representative avoiding finitely many points.**
Let `π : X ⟶ U` be a morphism from a normal variety `X` to a normal quasi-projective variety `U`
over a field `k`, `H` a `π`-ample `ℝ`-Cartier divisor on `X` and `Ξ` a finite set of points of
`X`. Then there is an `ℝ`-divisor `E ≥ 0` on `X` with `E ∼_{ℝ,U} H` and `Ξ ∩ Supp E = ∅`. -/
@[mmp "lem_bpr_ample_avoiding_points"]
public theorem IsRelativelyAmple.exists_nonneg_rLinearlyEquivalentOver_disjoint_supp
    {k : Type u} [Field k] {X U : Scheme.{u}} [IsLocallyNoetherian X] [CompactSpace X]
    [IsNormal X] [IrreducibleSpace X] {sU : U ⟶ Spec (.of k)}
    (hU : Mori.IsQuasiProjectiveVariety k sU) [IsNormal U] {π : X ⟶ U} {H : RDivisor X}
    (hH : IsRelativelyAmple π H) {Ξ : Set X} (hΞ : Ξ.Finite) :
    ∃ E : RDivisor X, 0 ≤ E ∧ RDivisor.RLinearlyEquivalentOver π E H ∧ Disjoint Ξ E.supp := by
  classical
  haveI : IsIntegral X := isIntegral_of_isNormal_of_irreducibleSpace
  obtain ⟨-, hqp⟩ := (isQuasiProjectiveVariety_iff k sU).1 hU
  haveI := Stacks.Ample.isInvertibleModule_unit (Spec (.of k))
  obtain ⟨M, hMinv, hM⟩ := exists_isAmple_of_isQuasiProjective sU
    (Stacks.Ample.unitModule _) (Stacks.Ample.isAmple_unitModule_of_isAffine _) hqp
  haveI := hMinv
  obtain ⟨m, r, L, hm, hr, hL, rfl⟩ := hH
  choose n B E hn hBc hB hEc hEeff hEdis φ hEeq using fun j =>
    exists_isEffective_of_isRelativelyAmpleCartier (π := π) M hM (hL j) hΞ
  have hnpos : ∀ j, (0 : ℝ) < n j := fun j => by exact_mod_cast hn j
  have hcoeff : ∀ P, (∑ j, (r j / n j : ℝ) • Divisor.toRDivisor (E j)).coeff P =
      ∑ j, (r j / n j : ℝ) * ((E j).coeff P : ℝ) := fun P => by
    simp only [DivisorWithCoeffs.coeff, Finsupp.finset_sum_apply, Finsupp.smul_apply,
      smul_eq_mul]
    exact Finset.sum_congr rfl fun j _ => rfl
  refine ⟨∑ j, (r j / n j : ℝ) • Divisor.toRDivisor (E j), ?_, ?_, ?_⟩
  · refine DivisorWithCoeffs.isEffective_iff_nonneg.1 fun P => ?_
    rw [hcoeff]
    refine Finset.sum_nonneg fun j _ => mul_nonneg (div_nonneg (hr j).le (hnpos j).le) ?_
    exact_mod_cast hEeff j P
  · refine ⟨m, m, fun j => r j / n j, φ, r, B, fun j => ⟨hBc j, hB j⟩, ?_⟩
    rw [← Finset.sum_sub_distrib, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun j _ => ?_
    have hcn : r j = r j / n j * n j := by
      field_simp [(hnpos j).ne']
    rw [hEeq j]
    simp only [map_add, map_nsmul, ← Nat.cast_smul_eq_nsmul ℝ]
    obtain ⟨c, hc, hcn'⟩ : ∃ c : ℝ, r j / n j = c ∧ r j = c * n j := ⟨_, rfl, hcn⟩
    rw [hc, hcn']
    module
  · refine Set.disjoint_left.2 fun x hx hxs => ?_
    obtain ⟨P, hP, hxP⟩ := DivisorWithCoeffs.mem_supp_iff.1 hxs
    rw [hcoeff] at hP
    obtain ⟨j, -, hj⟩ := Finset.exists_ne_zero_of_sum_ne_zero hP
    have hj' : (E j).coeff P ≠ 0 := fun h => hj (by simp [h])
    exact Set.disjoint_left.1 (hEdis j) hx (DivisorWithCoeffs.support_subset_supp hj' hxP)

end MMP.Flips

end
