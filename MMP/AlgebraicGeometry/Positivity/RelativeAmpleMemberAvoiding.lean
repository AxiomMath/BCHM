module
public import MMP.AlgebraicGeometry.Divisor.LinearSystem.RealOver
public import MMP.AlgebraicGeometry.Variety.QuasiProjective
public import MMP.AlgebraicGeometry.Positivity.EffectiveAmpleAvoidingPoints
public import MMP.AlgebraicGeometry.Positivity.RelativeAmpleBasics

/-!
# Members of a relatively ample real linear system avoiding given subsets

Let `k` be a field, `X` a normal variety and `U` a quasi-projective variety over `k`, and
`π : X ⟶ U` a morphism over `k`. Let `H` be a `π`-ample `ℝ`-Cartier divisor on `X`, and write
`|H/U|_ℝ` for the set of effective `ℝ`-divisors `C` on `X` with `C ∼_{ℝ,U} H`. For finitely many
nonempty subsets `Zⱼ ⊆ X` there is `C ∈ |H/U|_ℝ` with `Zⱼ ⊄ Supp C` for every `j`.

Write `H = ∑ₗ rₗ Aₗ` with real numbers `rₗ > 0` and `π`-ample Cartier divisors `Aₗ`, and choose a
point `xⱼ ∈ Zⱼ` for each `j`. For each `l` there are an integer `nₗ > 0` and an effective Cartier
divisor `Eₗ` with `Eₗ ∼_U nₗ Aₗ` whose support contains none of the points `xⱼ`. The divisor
`C = ∑ₗ (rₗ / nₗ) Eₗ` is effective, satisfies `C ∼_{ℝ,U} H`, and has support `⋃ₗ Supp Eₗ`, which
contains no `xⱼ`.

## Main results

* `Flips.IsRelativelyAmple.exists_mem_realLinearSystemOver_forall_not_subset_supp`: there is a
  member `C ∈ |H/U|_ℝ` with `Zⱼ ⊄ Supp C` for all `j`.

## Implementation notes

The statement is used in [BCHM, Section 3.6] for normal projective varieties `X` and `U` over `ℂ`
and irreducible closed subsets `Zⱼ`. In
`IsRelativelyAmple.exists_mem_realLinearSystemOver_forall_not_subset_supp` the field `k` is
arbitrary, `X` is normal and `U` is quasi-projective over `k`. The variety `X` is not assumed
quasi-projective, since the `π`-ampleness of `H` implies that `X` is quasi-projective over `k`, and
`U` is not assumed normal. The construction of `C` uses two facts about `U`: `U` carries an ample
invertible sheaf, and a `π`-ample Cartier divisor on `X` plus a large multiple of the pull-back of
an ample divisor on `U` is ample on `X`.

The subsets `Zⱼ ⊆ X` are arbitrary nonempty sets indexed by a finite type `ι`. A set is contained
in the closed set `Supp C` exactly when its closure is, and an irreducible closed subset is
nonempty by `IsIrreducible.nonempty`, so the statement for irreducible closed subsets `Zⱼ` is a
special case of the statement for arbitrary nonempty subsets `Zⱼ`.

## References

* [C. Birkar, P. Cascini, C. Hacon, J. McKernan, *Existence of minimal models for varieties of
  log general type*][BCHM], Section 3.6
-/

@[expose] public section

universe u v

open CategoryTheory AlgebraicGeometry

namespace MMP.Flips

open MMP.Mori

/-- An ample Cartier divisor has an effective Cartier representative of a multiple avoiding a
finite set. -/
private theorem exists_isEffective_of_isAmple' {X : Scheme.{u}} [IsIntegral X]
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

/-- The two spellings of the pull-back of modules agree. -/
private noncomputable def modulePullbackIsoPullback' {X X' : Scheme.{u}} (q : X' ⟶ X)
    (F : X.Modules) :
    (RingedSpaceModuleAdjunction.modulePullback q.toLRSHom.toShHom).obj F ≅
      (Scheme.Modules.pullback q).obj F :=
  (Adjunction.leftAdjointUniq
    (RingedSpaceModuleAdjunction.modulePullbackPushforwardAdjunction q.toLRSHom.toShHom)
    (Scheme.Modules.pullbackPushforwardAdjunction q)).app F

/-- A relatively ample Cartier divisor, twisted by the pull-back of a power of an ample sheaf on
the base, has an effective Cartier multiple avoiding a finite set. -/
private theorem exists_isEffective_of_isRelativelyAmpleCartier' {X U : Scheme.{u}} [IsIntegral X]
    [IsLocallyNoetherian X] [IsNormal X] [CompactSpace X] {π : X ⟶ U} (M : U.Modules)
    [Stacks.Ample.IsInvertibleModule U M] (hM : Stacks.Ample.IsAmple U M) {L : Divisor X}
    (hL : IsRelativelyAmpleCartier π L) {T : Set X} (hT : T.Finite) :
    ∃ (m : ℕ) (B E : Divisor X), 0 < m ∧ B.IsCartier ∧
      (∃ 𝒩 : U.Modules, Stacks.Ample.IsInvertibleModule U 𝒩 ∧
        Nonempty (B.divisorialSheaf ≅ (Scheme.Modules.pullback π).obj 𝒩)) ∧
      E.IsCartier ∧ E.IsEffective ∧ Disjoint T E.supp ∧
      ∃ φ : (RationalFunctions X)ˣ, E = m • L + m • B + principalDivisor φ := by
  classical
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
      (modulePullbackIsoPullback' π _ ≪≫ eB.symm) ≪≫ hLc.divisorialSheafTensorIso hBc
  have hDamp : Stacks.Ample.IsAmple X (L + B).divisorialSheaf :=
    (Stacks.RelativeVeryAmple.isAmple_congr _ _ e).mp hamp
  obtain ⟨m, hm, E, hEc, hEeff, ⟨φ, hφ⟩, hEdis⟩ := exists_isEffective_of_isAmple' hDc hDamp hT
  refine ⟨m, B, E, hm, hBc, ⟨_, inferInstance, ⟨eB⟩⟩, hEc, hEeff, hEdis, φ, ?_⟩
  rw [sub_eq_iff_eq_add.1 hφ, smul_add]
  abel

/-- **Members of a relatively ample real linear system avoiding finitely many subsets.** Let
`π : X ⟶ U` be a morphism over a field `k` from a normal variety `X` to a quasi-projective
variety `U`, and `H` a `π`-ample `ℝ`-Cartier divisor on `X`. For finitely many nonempty subsets
`Zⱼ ⊆ X` (for instance irreducible closed subsets) there is `C ∈ |H/U|_ℝ` with
`Zⱼ ⊄ Supp C` for every `j`. -/
@[mmp "lem_bcv_model_ample_member_avoids"]
public theorem IsRelativelyAmple.exists_mem_realLinearSystemOver_forall_not_subset_supp
    {k : Type u} [Field k] {X U : Scheme.{u}} [IsLocallyNoetherian X] [IsNormal X]
    [CompactSpace X] {sX : X ⟶ Spec (.of k)} {sU : U ⟶ Spec (.of k)} {π : X ⟶ U}
    (hX : Mori.IsNormalVariety k sX) (hU : Mori.IsQuasiProjectiveVariety k sU) (hπ : π ≫ sU = sX)
    {H : RDivisor X} (hH : IsRelativelyAmple π H)
    {ι : Type v} [Finite ι] (Z : ι → Set X) (hZ : ∀ j, (Z j).Nonempty) :
    ∃ C ∈ RDivisor.realLinearSystemOver π H, ∀ j, ¬ Z j ⊆ (C.supp : Set X) := by
  classical
  haveI : IsIntegral X := hX.1.toIsIntegral
  obtain ⟨-, hqp⟩ := (isQuasiProjectiveVariety_iff k sU).1 hU
  haveI := Stacks.Ample.isInvertibleModule_unit (Spec (.of k))
  obtain ⟨M, hMinv, hM⟩ := exists_isAmple_of_isQuasiProjective sU
    (Stacks.Ample.unitModule _) (Stacks.Ample.isAmple_unitModule_of_isAffine _) hqp
  haveI := hMinv
  obtain ⟨m, r, L, hm, hr, hL, rfl⟩ := hH
  obtain ⟨Ξ, hΞ, hΞmem⟩ : ∃ Ξ : Set X, Ξ.Finite ∧ ∀ j, (hZ j).some ∈ Ξ :=
    ⟨Set.range fun j => (hZ j).some, Set.finite_range _, fun j => ⟨j, rfl⟩⟩
  choose n B E hn hBc hB hEc hEeff hEdis φ hEeq using fun j =>
    exists_isEffective_of_isRelativelyAmpleCartier' (π := π) M hM (hL j) hΞ
  have hnpos : ∀ j, (0 : ℝ) < n j := fun j => Nat.cast_pos.2 (hn j)
  have hcoeff : ∀ P, (∑ j, (r j / n j : ℝ) • Divisor.toRDivisor (E j)).coeff P =
      ∑ j, (r j / n j : ℝ) * ((E j).coeff P : ℝ) := fun P => by
    simp only [DivisorWithCoeffs.coeff, Finsupp.finset_sum_apply, Finsupp.smul_apply,
      smul_eq_mul]
    exact Finset.sum_congr rfl fun j _ => rfl
  have h1 : 0 ≤ ∑ j, (r j / n j : ℝ) • Divisor.toRDivisor (E j) := by
    refine DivisorWithCoeffs.isEffective_iff_nonneg.1 fun P => ?_
    rw [hcoeff]
    refine Finset.sum_nonneg fun j _ => mul_nonneg (div_nonneg (hr j).le (hnpos j).le) ?_
    exact_mod_cast hEeff j P
  have h2 : RDivisor.RLinearlyEquivalentOver π (∑ j, (r j / n j : ℝ) • Divisor.toRDivisor (E j))
      (∑ j, r j • Divisor.toRDivisor (L j)) := by
    refine ⟨m, m, fun j => r j / n j, φ, r, B, fun j => ⟨hBc j, hB j⟩, ?_⟩
    rw [← Finset.sum_sub_distrib, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun j _ => ?_
    have hcn : r j = r j / n j * n j := by
      field_simp [(hnpos j).ne']
    rw [hEeq j]
    simp only [map_add, map_nsmul, ← Nat.cast_smul_eq_nsmul ℝ]
    obtain ⟨c, hc, hcn'⟩ : ∃ c : ℝ, r j / n j = c ∧ r j = c * n j := ⟨_, rfl, hcn⟩
    rw [hc, hcn']
    module
  have h3 : Disjoint Ξ (∑ j, (r j / n j : ℝ) • Divisor.toRDivisor (E j)).supp := by
    refine Set.disjoint_left.2 fun x hx hxs => ?_
    obtain ⟨P, hP, hxP⟩ := DivisorWithCoeffs.mem_supp_iff.1 hxs
    rw [hcoeff] at hP
    obtain ⟨j, -, hj⟩ := Finset.exists_ne_zero_of_sum_ne_zero hP
    have hj' : (E j).coeff P ≠ 0 := fun h => hj (by simp [h])
    exact Set.disjoint_left.1 (hEdis j) hx (DivisorWithCoeffs.support_subset_supp hj' hxP)
  exact ⟨_, ⟨h1, h2⟩, fun j hsub =>
    Set.disjoint_left.1 h3 (hΞmem j) (hsub (hZ j).some_mem)⟩

end MMP.Flips

end
