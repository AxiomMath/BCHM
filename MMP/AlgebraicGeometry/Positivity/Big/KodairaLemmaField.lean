module

public import MMP.AlgebraicGeometry.Positivity.BigAmplePlusEffective
public import MMP.AlgebraicGeometry.Intersection.PairingSeparation
public import MMP.AlgebraicGeometry.Positivity.Big.EffectiveCartierDominating

/-!
# Kodaira's lemma for `ℝ`-divisors over an arbitrary field

Let `k` be a field, `Y` a normal integral scheme projective over `Spec k` of dimension `d`, `D`
an `ℝ`-divisor and `H` an ample Cartier divisor on `Y`. Write `h⁰(M) = dim_k H⁰(Y, 𝒪_Y(M))`.
If there is `c > 0` with `h⁰(⌊mD⌋) > c mᵈ` for infinitely many integers `m ≥ 1`, then some
`⌊mD⌋ - m₀H` (with `m, m₀ ≥ 1`) is linearly equivalent to an effective divisor: there is
`φ ∈ k(Y)^×` with `div φ + ⌊mD⌋ - m₀H ≥ 0`.

## Main results

* `exists_principalDivisor_add_roundDown_sub_nsmul_nonneg`: Kodaira's lemma for `ℝ`-divisors on
  a normal projective integral scheme over a field.

## Implementation notes

"Projective integral scheme over `Spec k`" is `Mori.IsProjectiveVariety k sY` for the structure
morphism `sY : Y ⟶ Spec k`, which asks for no geometric integrality. Local Noetherianity and
quasi-compactness of `Y`, which follow from it, are carried as instances because divisors and
principal divisors are stated under them. The infinitely many `m` are the natural numbers `m ≥ 1`
in an infinite set, and `φ` is a unit of the ring of rational functions of `Y`, its function field.

## References

* [C. Birkar, P. Cascini, C. Hacon, J. McKernan, *Existence of minimal models for varieties of
  log general type*, §3.1][BCHM]
-/

open CategoryTheory AlgebraicGeometry MMP.Intersection

open scoped Stacks.SmallDerivedModel

universe u

namespace MMP.Mori.RDivisor

section Growth

open TwistGrowth

variable {k : Type u} [Field k] {X : Scheme.{u}}

/-- On a projective variety of dimension `n ≥ 1`, for Cartier divisors `B` and `D` there is
`C > 0` with `h⁰(mD) ≤ h⁰(B + mD) + C m^{n-1}` for all `m > 0`. -/
private theorem exists_cartierH0_le_add_pow (f : X ⟶ Spec (.of k))
    (hX : IsProjectiveVariety k f) {n : ℕ} (hn : topologicalKrullDim X = n)
    (hn1 : 1 ≤ n) (B D : X.CartierDivisor) :
    ∃ C : ℝ, 0 < C ∧ ∀ m : ℕ, 0 < m → (cartierH0 k f (m • D) : ℝ) ≤
      cartierH0 k f (B + m • D) + C * (m : ℝ) ^ (n - 1) := by
  have : IsIntegral X := hX.toIsIntegral
  have : LocallyOfFiniteType f := hX.toLocallyOfFiniteType
  have : IsLocallyNoetherian X := LocallyOfFiniteType.isLocallyNoetherian f
  have : IsProper f := isProper_of_isProjectiveMorphism f hX.isProjective
  set O := SheafOfModules.unit X.ringCatSheaf
  have hO := Stacks.AlgebraicGeometry.CurveEulerBridge.isCoherent_unit k f
  have hsuppO : _root_.SheafOfModules.supp O = Set.univ := supp_unit_eq_univ X
  have hdimO : natDimSupp O = n := by
    have := coe_natDimSupp_eq k f O (by rw [hsuppO]; exact Set.univ_nonempty.ne_empty)
    rw [topologicalKrullDim_supp_unit, hn] at this
    exact_mod_cast this
  obtain ⟨s, hs⟩ := exists_isRegularMeromorphicSection_of_hasNoEmbeddedPoints X
    (PlaneConic.hasNoEmbeddedPoints_of_isIntegral X) (sh B)
  obtain ⟨S, T, hS, hT, cS1, cS2, cS3, cT1, cT2, cT3, ⟨eS⟩, ⟨eT⟩, ⟨e01⟩, -, -, hS3, -⟩ :=
    exists_differenceSequences_of_supp_eq_univ k f (sh B) O hO (by omega)
      (PlaneConic.hasNoEmbeddedPoints_of_isIntegral X) hsuppO s hs
  have hd3 : topologicalKrullDim (_root_.SheafOfModules.supp S.X₃) ≤
      ((n - 1 : ℕ) : WithBot ℕ∞) := by
    by_cases h : _root_.SheafOfModules.supp S.X₃ = ∅
    · rw [(topologicalKrullDim_supp_eq_bot_iff _).2 h]; exact bot_le
    · rw [← coe_natDimSupp_eq k f _ h]
      exact_mod_cast (by omega : natDimSupp S.X₃ ≤ n - 1)
  obtain ⟨C, hC, hb⟩ :=
    MMP.Foundations.exists_finrank_cohomologyOverField_zero_twistedSheaf_le_pow k f (sh D) S.X₃
      cS3 (n - 1) hd3
  refine ⟨C, hC, fun m hm => ?_⟩
  obtain ⟨z⟩ := nonempty_sheaf_zero_iso (X := X)
  obtain ⟨i2⟩ := nonempty_twistedSheaf_iso (z ≪≫ eS.symm) D (m : ℤ)
  have eA : sh (0 + B) ≅ T.X₂ :=
    (MMP.CartierDivisorSheaf.sheafMulIso 0 B).symm ≪≫
      ((tens X).mapIso z).app (sh B) ≪≫ eT.symm
  obtain ⟨i3⟩ := nonempty_twistedSheaf_iso eA D (m : ℤ)
  have h2 : cartierH0 k f (m • D) = Module.finrank k (cohomologyOverField k f
      (twistedSheaf S.X₂ (fun _ : Fin 1 => sh D) (fun _ => (m : ℤ))) 0) := by
    rw [cartierH0_eq_finrank, finrank_cohomologyOverField_eq_of_iso k f i2 0, zero_add,
      natCast_zsmul]
  have h3 : cartierH0 k f (B + m • D) = Module.finrank k (cohomologyOverField k f
      (twistedSheaf T.X₂ (fun _ : Fin 1 => sh D) (fun _ => (m : ℤ))) 0) := by
    rw [cartierH0_eq_finrank, finrank_cohomologyOverField_eq_of_iso k f i3 0, natCast_zsmul,
      zero_add]
  have hle1 := finrank_twistedSheaf_le_add k f (fun _ : Fin 1 => sh D) hS cS1 cS2 cS3
    (fun _ => (m : ℤ))
  have hle2 := finrank_twistedSheaf_le_of_shortExact k f (fun _ : Fin 1 => sh D) hT cT2
    (fun _ => (m : ℤ))
  rw [finrank_cohomologyOverField_eq_of_iso k f (twistedSheafIsoOfIso _ e01 _) 0] at hle1
  have hb' := hb m (by exact_mod_cast hm)
  push_cast at hb'
  rw [h2, h3]
  calc _ ≤ ((Module.finrank k (cohomologyOverField k f
          (twistedSheaf T.X₁ (fun _ : Fin 1 => sh D) (fun _ => (m : ℤ))) 0) +
        Module.finrank k (cohomologyOverField k f
          (twistedSheaf S.X₃ (fun _ : Fin 1 => sh D) (fun _ => (m : ℤ))) 0) : ℕ) : ℝ) := by
        exact_mod_cast hle1
    _ ≤ _ := by push_cast; gcongr

end Growth

section Sections

variable {k : Type u} [Field k] {X : Scheme.{u}}

/-- An `R`-linear equivalence between `R`-modules that are `k`-vector spaces through a ring map
`φ : k →+* R` preserves the `k`-dimension. -/
private theorem finrank_compHom_eq {R : Type*} [CommRing R] (φ : k →+* R) {M N : Type*}
    [AddCommGroup M] [Module R M] [AddCommGroup N] [Module R N] (g : M ≃ₗ[R] N) :
    (letI := Module.compHom M φ; Module.finrank k M) =
      (letI := Module.compHom N φ; Module.finrank k N) := by
  letI := Module.compHom M φ
  letI := Module.compHom N φ
  let g' : M ≃ₗ[k] N :=
    { g.toEquiv with map_add' := g.map_add, map_smul' := fun c x => g.map_smul (φ c) x }
  exact g'.finrank_eq

omit [Field k] in
/-- The `Γ(X, 𝒪_X)`-linear isomorphism `Γ(X, L) ≃ Γ(X, L')` induced by an isomorphism `L ≅ L'`. -/
private noncomputable def sectionsLinearEquiv {L L' : X.Modules} (e : L ≅ L') :
    Γ(L, ⊤) ≃ₗ[Γ(X, ⊤)] Γ(L', ⊤) where
  toFun := e.hom.app ⊤
  invFun := e.inv.app ⊤
  map_add' := map_add _
  map_smul' _ s := Scheme.Modules.Hom.app_smul e.hom _ s
  left_inv s := by
    change ((e.hom ≫ e.inv).app ⊤) s = s
    rw [Iso.hom_inv_id]
    rfl
  right_inv s := by
    change ((e.inv ≫ e.hom).app ⊤) s = s
    rw [Iso.inv_hom_id]
    rfl

variable [IsLocallyNoetherian X] [IsNormal X] (sX : X ⟶ Spec (.of k))

/-- `h⁰` of a Cartier divisor `A` equals `h⁰` of a divisor `D` with `𝒪_X(A) ≅ 𝒪_X(D)`. -/
private theorem cartierH0_eq_h0 (A : X.CartierDivisor) (D : Divisor X)
    (e : MMP.CartierDivisor.sheaf A ≅ D.divisorialSheaf) :
    cartierH0 k sX A = D.h0 k sX :=
  finrank_compHom_eq (scalarsToGlobalSections k sX) (sectionsLinearEquiv e)

private theorem scalarsToGlobalSections_eq_appLE :
    scalarsToGlobalSections k sX =
      ((Scheme.ΓSpecIso (.of k)).inv ≫ sX.appLE ⊤ ⊤ (by simp)).hom := by
  have : sX.appLE ⊤ ⊤ (by simp) = sX.appTop := by
    simp [Scheme.Hom.appLE]
    exact Category.comp_id _
  rw [this]
  rfl

/-- The global sections of `𝒪_X(D)`, `D` Cartier on a proper `k`-scheme, are finite over `k`. -/
private theorem finite_divisorialSubmodule_top [IsProper sX] [CompactSpace X]
    {D : Divisor X} (hD : D.IsCartier) :
    letI := Module.compHom (D.divisorialSubmodule ⊤) (scalarsToGlobalSections k sX);
    Module.Finite k (D.divisorialSubmodule ⊤) := by
  have := hD.isInvertibleModule_divisorialSheaf
  have := Stacks.AlgebraicGeometry.CurveEulerBridge.isCoherent_of_isFiniteLocallyFreeOfRank k sX
    D.divisorialSheaf 1
  have := finiteDimensional_cohomologyOverField_of_isProper k sX D.divisorialSheaf 0
  have e := (cohomologyOverFieldZeroLinearIso k sX D.divisorialSheaf).toLinearEquiv
  have key : ∀ ψ : k →+* Γ(X, ⊤),
      ψ = ((Scheme.ΓSpecIso (.of k)).inv ≫ sX.appLE ⊤ ⊤ (by simp)).hom →
        (letI := Module.compHom (D.divisorialSubmodule ⊤) ψ;
          Module.Finite k (D.divisorialSubmodule ⊤)) := by
    rintro ψ rfl
    have := Module.Finite.equiv e
    exact this
  exact key _ (scalarsToGlobalSections_eq_appLE sX)

variable [CompactSpace X]

open TwistGrowth in
private theorem nonempty_sheaf_nsmul_iso {A : X.CartierDivisor} {a : Divisor X}
    (ha : a.IsCartier) (eA : MMP.CartierDivisor.sheaf A ≅ a.divisorialSheaf) (n : ℕ) :
    Nonempty (MMP.CartierDivisor.sheaf (n • A) ≅ (n • a).divisorialSheaf) := by
  induction n with
  | zero =>
    obtain ⟨z⟩ := nonempty_sheaf_zero_iso (X := X)
    exact ⟨eqToIso (by rw [zero_smul]) ≪≫ z ≪≫ (Divisor.divisorialSheafZeroIso).symm ≪≫
      eqToIso (by rw [zero_smul])⟩
  | succ n ih =>
    obtain ⟨e⟩ := ih
    exact ⟨eqToIso (by rw [succ_nsmul]) ≪≫
      (MMP.CartierDivisorSheaf.sheafMulIso (n • A) A).symm ≪≫
      Stacks.RelativeVeryAmple.tensorModulesMapIso X e eA ≪≫
      (ha.nsmul n).divisorialSheafTensorIso ha ≪≫ eqToIso (by rw [succ_nsmul])⟩

private theorem nonempty_sheaf_add_iso {A B : X.CartierDivisor} {a b : Divisor X}
    (ha : a.IsCartier) (hb : b.IsCartier)
    (eA : MMP.CartierDivisor.sheaf A ≅ a.divisorialSheaf)
    (eB : MMP.CartierDivisor.sheaf B ≅ b.divisorialSheaf) :
    Nonempty (MMP.CartierDivisor.sheaf (B + A) ≅ (b + a).divisorialSheaf) :=
  ⟨(MMP.CartierDivisorSheaf.sheafMulIso B A).symm ≪≫
      Stacks.RelativeVeryAmple.tensorModulesMapIso X eB eA ≪≫
      hb.divisorialSheafTensorIso ha⟩

/-- **`h⁰` of Cartier divisors changes by `O(m^{n-1})` under a fixed twist.** On a projective
variety of dimension `n ≥ 1`, for Cartier divisors `G` and `E` there is `C > 0` with
`h⁰(mG) ≤ h⁰(mG - E) + C m^{n-1}` for all `m > 0`. -/
private theorem exists_h0_le_h0_sub_add_pow (f : X ⟶ Spec (.of k))
    (hX : IsProjectiveVariety k f) {n : ℕ} (hn : topologicalKrullDim X = n) (hn1 : 1 ≤ n)
    {G E : Divisor X} (hG : G.IsCartier) (hE : E.IsCartier) :
    ∃ C : ℝ, 0 < C ∧ ∀ m : ℕ, 0 < m → ((m • G).h0 k f : ℝ) ≤
      ((m • G - E).h0 k f : ℝ) + C * (m : ℝ) ^ (n - 1) := by
  have : IsIntegral X := hX.toIsIntegral
  haveI := hG.isInvertibleModule_divisorialSheaf
  haveI := hE.neg.isInvertibleModule_divisorialSheaf
  obtain ⟨A, ⟨eA⟩⟩ := MMP.Fourfold.exists_nonempty_iso_cartierDivisor_sheaf G.divisorialSheaf
  obtain ⟨B, ⟨eB⟩⟩ := MMP.Fourfold.exists_nonempty_iso_cartierDivisor_sheaf (-E).divisorialSheaf
  obtain ⟨C, hC, h⟩ := exists_cartierH0_le_add_pow f hX hn hn1 B A
  refine ⟨C, hC, fun m hm => ?_⟩
  obtain ⟨e1⟩ := nonempty_sheaf_nsmul_iso hG eA.symm m
  obtain ⟨e2⟩ := nonempty_sheaf_add_iso (hG.nsmul m) hE.neg e1 eB.symm
  have h1 := cartierH0_eq_h0 f (m • A) (m • G) e1
  have h2 := cartierH0_eq_h0 f (B + m • A) (-E + m • G) e2
  have := h m hm
  rwa [h1, h2, neg_add_eq_sub] at this

end Sections

section LinearAlgebra

variable {k : Type*} [Field k] {R : Type*} [CommRing R] (φ : k →+* R) {M : Type*}
  [AddCommGroup M] [Module R M]

/-- An `R`-submodule as a `k`-subspace of `M`, with the `k`-structure through `φ`. -/
private def toSubspace (A : Submodule R M) :
    letI := Module.compHom M φ; Submodule k M :=
  letI := Module.compHom M φ
  { carrier := A
    add_mem' := A.add_mem
    zero_mem' := A.zero_mem
    smul_mem' := fun c _ hx => A.smul_mem (φ c) hx }

private theorem finrank_compHom_eq_finrank_toSubspace (A : Submodule R M) :
    (letI := Module.compHom A φ; Module.finrank k A) =
      (letI := Module.compHom M φ; Module.finrank k (toSubspace φ A)) := by
  letI := Module.compHom M φ
  letI := Module.compHom A φ
  let e : A ≃ₗ[k] toSubspace φ A :=
    { toFun := fun x => ⟨x.1, x.2⟩
      invFun := fun x => ⟨x.1, x.2⟩
      map_add' := fun _ _ => rfl
      map_smul' := fun _ _ => rfl
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl }
  exact e.finrank_eq

/-- For `R`-submodules `V, W₁ ≤ W` of `M`, with `W` finite over `k`,
`dim V + dim W₁ ≤ dim W + dim (V ⊓ W₁)`. -/
private theorem finrank_add_le_finrank_add_finrank_inf (V W₁ W : Submodule R M)
    (hV : V ≤ W) (hW₁ : W₁ ≤ W)
    (hW : letI := Module.compHom W φ; Module.Finite k W) :
    (letI := Module.compHom V φ; Module.finrank k V) +
        (letI := Module.compHom W₁ φ; Module.finrank k W₁) ≤
      (letI := Module.compHom W φ; Module.finrank k W) +
        (letI := Module.compHom (V ⊓ W₁ : Submodule R M) φ;
          Module.finrank k (V ⊓ W₁ : Submodule R M)) := by
  rw [finrank_compHom_eq_finrank_toSubspace, finrank_compHom_eq_finrank_toSubspace,
    finrank_compHom_eq_finrank_toSubspace, finrank_compHom_eq_finrank_toSubspace]
  letI := Module.compHom M φ
  letI := Module.compHom W φ
  have hWfin : FiniteDimensional k (toSubspace φ W) := by
    let e : W ≃ₗ[k] toSubspace φ W :=
      { toFun := fun x => ⟨x.1, x.2⟩
        invFun := fun x => ⟨x.1, x.2⟩
        map_add' := fun _ _ => rfl
        map_smul' := fun _ _ => rfl
        left_inv := fun _ => rfl
        right_inv := fun _ => rfl }
    exact Module.Finite.equiv e
  have h1 : toSubspace φ V ≤ toSubspace φ W := hV
  have h2 : toSubspace φ W₁ ≤ toSubspace φ W := hW₁
  have hVfin : FiniteDimensional k (toSubspace φ V) := Submodule.finiteDimensional_of_le h1
  have hW₁fin : FiniteDimensional k (toSubspace φ W₁) := Submodule.finiteDimensional_of_le h2
  have h3 : toSubspace φ (V ⊓ W₁) = toSubspace φ V ⊓ toSubspace φ W₁ := rfl
  have h4 := Submodule.finrank_sup_add_finrank_inf_eq (toSubspace φ V) (toSubspace φ W₁)
  have h5 : Module.finrank k ↥(toSubspace φ V ⊔ toSubspace φ W₁) ≤
      Module.finrank k (toSubspace φ W) :=
    Submodule.finrank_mono (sup_le h1 h2)
  rw [h3]
  omega

end LinearAlgebra

section Counting

variable {k : Type u} [Field k] {X : Scheme.{u}} [IsLocallyNoetherian X] [IsNormal X]
  [CompactSpace X] (sX : X ⟶ Spec (.of k))

/-- **Counting sections.** Let `a ≤ b` be divisors with `b` Cartier on a proper `k`-scheme, and
`e ≥ 0` a divisor whose components are not components of `a` or `b`. Then
`h⁰(a) - h⁰(a - e) ≤ h⁰(b) - h⁰(b - e)`. -/
private theorem h0_add_h0_sub_le [IsProper sX] {a b e : Divisor X} (hb : b.IsCartier)
    (hab : a ≤ b) (he : 0 ≤ e) (hc : ∀ P : PrimeDivisor X, e.coeff P ≠ 0 →
      a.coeff P = 0 ∧ b.coeff P = 0) :
    a.h0 k sX + (b - e).h0 k sX ≤ b.h0 k sX + (a - e).h0 k sX := by
  have hV : a.divisorialSubmodule ⊤ ≤ b.divisorialSubmodule ⊤ :=
    Divisor.divisorialSubmodule_mono hab _
  have hW₁ : (b - e).divisorialSubmodule ⊤ ≤ b.divisorialSubmodule ⊤ :=
    Divisor.divisorialSubmodule_mono (by rw [sub_le_self_iff]; exact he) _
  have hU : a.divisorialSubmodule ⊤ ⊓ (b - e).divisorialSubmodule ⊤ =
      (a - e).divisorialSubmodule ⊤ := by
    refine le_antisymm (fun φ hφ => ?_) (le_inf
      (Divisor.divisorialSubmodule_mono (by rw [sub_le_self_iff]; exact he) _)
      (Divisor.divisorialSubmodule_mono (sub_le_sub_right hab e) _))
    intro E hE
    have h1 := hφ.1 E hE
    have h2 := hφ.2 E hE
    by_cases hEe : e.coeff E = 0
    · rw [DivisorWithCoeffs.coeff_sub, hEe, sub_zero]
      exact h1
    · obtain ⟨ha0, hb0⟩ := hc E hEe
      rw [DivisorWithCoeffs.coeff_sub, ha0, zero_sub]
      rw [DivisorWithCoeffs.coeff_sub, hb0, zero_sub] at h2
      exact h2
  have := finrank_add_le_finrank_add_finrank_inf (scalarsToGlobalSections k sX)
    (a.divisorialSubmodule ⊤) ((b - e).divisorialSubmodule ⊤) (b.divisorialSubmodule ⊤) hV hW₁
    (finite_divisorialSubmodule_top sX hb)
  rwa [hU] at this

end Counting

section ZeroDivisor

open RingedSpaceModuleAdjunction Stacks.Ample Stacks.RelativeVeryAmple

variable {X : Scheme.{u}} [IsLocallyNoetherian X] [IsNormal X] [IsIntegral X] [CompactSpace X]

/-- A prime divisor is not the generic point of an integral scheme. -/
private theorem genericPoint_ne_genericPoint (P : PrimeDivisor X) :
    P.genericPoint ≠ genericPoint X := by
  intro h
  have h1 : Order.coheight P.genericPoint = 1 :=
    AlgebraicGeometry.PrimeDivisor.coheight_genericPoint P
  rw [h] at h1
  have : Order.coheight (genericPoint X) = 0 := by
    rw [Order.coheight_eq_zero]
    intro y _
    exact (genericPoint_spec X).specializes (Set.mem_univ y)
  rw [this] at h1
  exact zero_ne_one h1

/-- `𝒪_X(mA) ≅ 𝒪_X(A)^{⊗ m}` for a Cartier divisor `A`. -/
private noncomputable def divisorialSheafNsmulIso {A : Divisor X} (hA : A.IsCartier) (m : ℕ) :
    haveI := hA.isInvertibleModule_divisorialSheaf
    (m • A).divisorialSheaf ≅ Stacks.Ample.tensorPowModule X A.divisorialSheaf (m : ℤ) := by
  haveI := hA.isInvertibleModule_divisorialSheaf
  induction m with
  | zero =>
    exact eqToIso (by rw [zero_smul]) ≪≫ Divisor.divisorialSheafZeroIso ≪≫
      (Stacks.Ample.tensorPowModuleZeroIso X A.divisorialSheaf).symm
  | succ n ih =>
    exact eqToIso (by rw [succ_nsmul]) ≪≫
      ((hA.nsmul n).divisorialSheafTensorIso hA).symm ≪≫
      ((Stacks.SheafOfModules.Tensor.sheafTensor _).mapIso ih).app _ ≪≫
      ((Stacks.SheafOfModules.Tensor.sheafTensor _).obj _).mapIso
        (Stacks.Ample.tensorPowModuleOneIso X A.divisorialSheaf).symm ≪≫
      Stacks.Ample.tensorPowModuleAddIso X A.divisorialSheaf (n : ℤ) 1 ≪≫
      eqToIso (by push_cast; rfl)

/-- A nonzero section `σ` of `𝒪_X(M)` is the rational function `φ` with `div φ + M = (σ)₀`;
multiplication by `φ⁻¹` carries it to the section `1` of `𝒪_X((σ)₀)`. -/
private theorem divisorialSheafMulIso_app_eq_oneSection {M : Divisor X}
    (σ : M.divisorialSubmodule ⊤) (hσ : σ ≠ 0) :
    ((Divisor.divisorialSheafMulIso (D := M) (D' := M.zeroDivisor σ hσ)
        (Divisor.isUnit_sectionToRationalFunctions hσ).unit⁻¹ fun E => by
          rw [Divisor.zeroDivisor_eq, DivisorWithCoeffs.coeff_add, coeff_principalDivisor,
            PrimeDivisor.ord_inv]; ring).hom.app ⊤ σ) =
      MMP.Threefold.Mori.oneSection (M.zeroDivisor_nonneg σ hσ) := by
  refine Subtype.ext (funext fun Z => ?_)
  change ((Divisor.isUnit_sectionToRationalFunctions hσ).unit⁻¹ : (RationalFunctions X)ˣ).1 Z.1 *
      σ.1 Z = ((Divisor.structureSheafToDivisorialSheaf _).app ⊤ (1 : Γ(X, ⊤))).1 Z
  rw [Divisor.coe_structureSheafToDivisorialSheaf_app, map_one]
  have h1 : σ.1 Z = ((Divisor.isUnit_sectionToRationalFunctions hσ).unit :
      RationalFunctions X) Z.1 := rfl
  rw [h1, ← Pi.mul_apply, ← Units.val_mul, inv_mul_cancel, Units.val_one]
  rfl

/-- The nonvanishing locus of a section of `𝒪_X(M)` is the complement of its divisor of zeros,
for a Cartier divisor `M`. -/
private theorem nonvanishingLocus_eq_compl_supp_zeroDivisor {M : Divisor X} (hM : M.IsCartier)
    (σ : M.divisorialSubmodule ⊤) (hσ : σ ≠ 0) :
    haveI := hM.isInvertibleModule_divisorialSheaf
    Stacks.Ample.nonvanishingLocus M.divisorialSheaf σ = ((M.zeroDivisor σ hσ).supp : Set X)ᶜ := by
  haveI := hM.isInvertibleModule_divisorialSheaf
  have hZc : (M.zeroDivisor σ hσ).IsCartier := by
    rw [Divisor.zeroDivisor_eq]
    exact (Divisor.isCartier_principalDivisor _).add hM
  haveI := hZc.isInvertibleModule_divisorialSheaf
  rw [← Stacks.CokernelSupport.nonvanishingLocus_iso_app (Divisor.divisorialSheafMulIso (D := M)
    (D' := M.zeroDivisor σ hσ) (Divisor.isUnit_sectionToRationalFunctions hσ).unit⁻¹ fun E => by
      rw [Divisor.zeroDivisor_eq, DivisorWithCoeffs.coeff_add, coeff_principalDivisor,
        PrimeDivisor.ord_inv]; ring) σ]
  rw [divisorialSheafMulIso_app_eq_oneSection σ hσ]
  exact MMP.Threefold.Mori.nonvanishingLocus_oneSection _ hZc

/-- **An effective Cartier divisor in `|nH|` avoiding finitely many prime divisors.** If `H` is an
ample Cartier divisor on a normal integral scheme and `S` is a finite set of prime divisors, there
are `n ≥ 1` and a rational function `ψ` such that `div ψ + nH` is an effective Cartier divisor
with coefficient zero along every prime divisor of `S`. -/
private theorem exists_principalDivisor_add_nsmul_nonneg_coeff_eq_zero {H : Divisor X}
    (hH : H.IsCartier) (hamp : H.IsAmple hH) (S : Finset (PrimeDivisor X)) :
    ∃ (n : ℕ) (ψ : (RationalFunctions X)ˣ), 1 ≤ n ∧ 0 ≤ principalDivisor ψ + n • H ∧
      (principalDivisor ψ + n • H).IsCartier ∧
      ∀ P ∈ S, (principalDivisor ψ + n • H).coeff P = 0 := by
  haveI := hH.isInvertibleModule_divisorialSheaf
  have hfin : (insert (genericPoint X) ((fun P : PrimeDivisor X => P.genericPoint) '' (S : Set _)) :
      Set X).Finite := (S.finite_toSet.image _).insert _
  obtain ⟨n, hn, s, -, hsub, -⟩ :=
    Stacks.AmpleFiniteAffineNonvanishing.exists_affine_nonvanishingOpen_containing_finite
      H.divisorialSheaf hamp hfin ⊤ (fun _ _ => trivial)
  haveI := (hH.nsmul n).isInvertibleModule_divisorialSheaf
  let e := divisorialSheafNsmulIso hH n
  let σ : (n • H).divisorialSubmodule ⊤ := e.inv.app ⊤ s
  have hnv : Stacks.Ample.nonvanishingLocus (n • H).divisorialSheaf σ =
      Stacks.Ample.nonvanishingLocus (Stacks.Ample.tensorPowModule X H.divisorialSheaf (n : ℤ))
        s :=
    (Stacks.CokernelSupport.nonvanishingLocus_iso_app e.symm s)
  have hnv' : ∀ x ∈ (insert (genericPoint X)
      ((fun P : PrimeDivisor X => P.genericPoint) '' (S : Set _)) : Set X),
      x ∈ Stacks.Ample.nonvanishingLocus (n • H).divisorialSheaf σ := by
    intro x hx
    rw [hnv, ← Stacks.AmpleTheory.coe_powNonvanishingOpen]
    exact hsub hx
  have hσ : σ ≠ 0 := by
    intro h0
    have h1 := hnv' (genericPoint X) (Set.mem_insert _ _)
    have h4 : ∀ t : Γ((n • H).divisorialSheaf, ⊤), t = 0 →
        genericPoint X ∉ Stacks.Ample.nonvanishingLocus (n • H).divisorialSheaf t := by
      intro t ht
      rw [ht, Stacks.Ample.nonvanishingLocus_zero]
      exact id
    exact h4 σ h0 h1
  have hzc : ((n • H).zeroDivisor σ hσ).IsCartier := by
    rw [Divisor.zeroDivisor_eq]
    exact (Divisor.isCartier_principalDivisor _).add (hH.nsmul n)
  refine ⟨n, (Divisor.isUnit_sectionToRationalFunctions hσ).unit, hn, ?_, ?_, ?_⟩
  · exact (n • H).zeroDivisor_nonneg σ hσ
  · exact hzc
  · intro P hP
    by_contra hne
    have hPs : P.genericPoint ∈ (((n • H).zeroDivisor σ hσ).supp : Set X) := by
      refine DivisorWithCoeffs.mem_supp_iff.mpr ⟨P, hne, ?_⟩
      rw [AlgebraicGeometry.PrimeDivisor.support_eq_closure]
      exact subset_closure rfl
    have h1 := hnv' P.genericPoint (Set.mem_insert_of_mem _ ⟨P, hP, rfl⟩)
    rw [nonvanishingLocus_eq_compl_supp_zeroDivisor (hH.nsmul n) σ hσ] at h1
    exact h1 hPs

end ZeroDivisor

section Misc

open TopologicalSpace

/-- If `x` specializes to a different point `y`, the space has topological Krull dimension at
least one. -/
private theorem one_le_topologicalKrullDim_of_specializes {X : Type*} [TopologicalSpace X]
    [T0Space X] {x y : X} (h : x ⤳ y) (hne : x ≠ y) :
    (1 : WithBot ℕ∞) ≤ topologicalKrullDim X := by
  let a : IrreducibleCloseds X := ⟨closure {y}, isIrreducible_singleton.closure, isClosed_closure⟩
  let b : IrreducibleCloseds X := ⟨closure {x}, isIrreducible_singleton.closure, isClosed_closure⟩
  have hab : a < b := by
    refine lt_of_le_of_ne (specializes_iff_closure_subset.mp h) ?_
    intro heq
    have : (closure {x} : Set X) ⊆ closure {y} := by
      have := congrArg (fun s : IrreducibleCloseds X => (s : Set X)) heq
      exact this.symm.subset
    exact hne (h.antisymm (specializes_iff_closure_subset.mpr this)).eq
  let l : LTSeries (IrreducibleCloseds X) := RelSeries.cons (RelSeries.singleton _ b) a hab
  have hl : l.length = 1 := rfl
  have := Order.LTSeries.length_le_krullDim l
  rw [hl] at this
  exact_mod_cast this

variable {k : Type u} [Field k] {X : Scheme.{u}} [IsLocallyNoetherian X] [IsNormal X]

/-- A divisor with `h⁰ > 0` has a nonzero global section. -/
private theorem exists_ne_zero_of_h0_pos (sX : X ⟶ Spec (.of k)) {D : Divisor X}
    (h : 0 < D.h0 k sX) : ∃ σ : D.divisorialSubmodule ⊤, σ ≠ 0 := by
  by_contra hne
  simp only [ne_eq, not_exists, not_not] at hne
  haveI : Subsingleton (D.divisorialSubmodule ⊤) := ⟨fun a b => (hne a).trans (hne b).symm⟩
  unfold Divisor.h0 at h
  letI := Module.compHom (D.divisorialSubmodule ⊤) (scalarsToGlobalSections k sX)
  rw [Module.finrank_zero_of_subsingleton] at h
  exact lt_irrefl 0 h

/-- A Cartier divisor with ample `𝒪_X(L)` is ample over `Spec k`. -/
private theorem isRelativelyAmpleCartier_of_isAmple [CompactSpace X] (sX : X ⟶ Spec (.of k))
    [LocallyOfFiniteType sX] [QuasiCompact sX] {L : Divisor X} (hL : L.IsCartier)
    (hA : L.IsAmple hL) : MMP.Flips.IsRelativelyAmpleCartier sX L := by
  have := hL.isInvertibleModule_divisorialSheaf
  have h := (Stacks.AmpleRelativeFiniteType.tfae_six sX L.divisorialSheaf).out 1 2
  exact ⟨hL, (h.1 hA).2⟩

private theorem roundDown_smul_le_nsmul {Y : Scheme.{u}} [IsLocallyNoetherian Y] [IsNormal Y]
    {D : RDivisor Y} {G : Divisor Y} (hGD : ∀ P, D.coeff P ≤ (G.coeff P : ℝ)) (m : ℕ) :
    DivisorWithCoeffs.roundDown ((m : ℝ) • D) ≤ m • G := by
  intro P
  change (DivisorWithCoeffs.roundDown ((m : ℝ) • D)).coeff P ≤ (m • G).coeff P
  rw [DivisorWithCoeffs.coeff_roundDown, DivisorWithCoeffs.coeff_smul,
    DivisorWithCoeffs.coeff_smul]
  have h1 : D.coeff P ≤ (G.coeff P : ℝ) := hGD P
  have h2 : (⌊(m : ℝ) • D.coeff P⌋ : ℝ) ≤ (m : ℝ) • D.coeff P := Int.floor_le _
  have h3 : ((m • G.coeff P : ℤ) : ℝ) = (m : ℝ) • (G.coeff P : ℝ) := by
    push_cast; simp
  have h4 : (⌊(m : ℝ) • D.coeff P⌋ : ℝ) ≤ ((m • G.coeff P : ℤ) : ℝ) := by
    rw [h3]
    refine h2.trans ?_
    simp only [smul_eq_mul]
    exact mul_le_mul_of_nonneg_left h1 (Nat.cast_nonneg m)
  exact_mod_cast h4

private theorem false_of_pow_bound {c C a : ℝ} {d m : ℕ} (hc : 0 < c) (hd : 0 < d) (hm : 0 < m)
    (hCm : C < (m : ℝ) * c) (hgrow : c * (m : ℝ) ^ d < a) (hk : a ≤ C * (m : ℝ) ^ (d - 1)) :
    False := by
  have hpow : (m : ℝ) ^ d = (m : ℝ) ^ (d - 1) * m := by
    rw [← pow_succ]
    congr 1
    omega
  have hpos' : 0 < (m : ℝ) ^ (d - 1) := pow_pos (Nat.cast_pos.mpr hm) _
  rw [hpow] at hgrow
  have h5 : C * (m : ℝ) ^ (d - 1) < (m : ℝ) * c * (m : ℝ) ^ (d - 1) :=
    mul_lt_mul_of_pos_right hCm hpos'
  nlinarith

end Misc

/-- **Kodaira's lemma for `ℝ`-divisors over an arbitrary field.** Let `Y` be a normal integral
scheme projective over a field `k`, of dimension `d`, `D` an `ℝ`-divisor and `H` an ample Cartier
divisor on `Y`. If `h⁰(⌊mD⌋) > c mᵈ` for some `c > 0` and infinitely many `m ≥ 1`, then there are
`m, m₀ ≥ 1` and a rational function `φ` with `div φ + ⌊mD⌋ - m₀H ≥ 0`. -/
@[mmp "lem_bpr_kodaira_field"]
public theorem exists_principalDivisor_add_roundDown_sub_nsmul_nonneg {k : Type u} [Field k]
    {Y : Scheme.{u}} (sY : Y ⟶ Spec (.of k)) [IsProjectiveVariety k sY] [IsLocallyNoetherian Y]
    [CompactSpace Y] [IsNormal Y] {d : ℕ} (hd : topologicalKrullDim Y = d) (D : RDivisor Y)
    {H : Divisor Y} (hH : H.IsCartier) (hHa : H.IsAmple hH) {c : ℝ} (hc : 0 < c)
    (hinf : {m : ℕ | 1 ≤ m ∧ c * (m : ℝ) ^ d <
      (Divisor.h0 k sY (DivisorWithCoeffs.roundDown ((m : ℝ) • D)) : ℝ)}.Infinite) :
    ∃ m m₀ : ℕ, 1 ≤ m ∧ 1 ≤ m₀ ∧ ∃ φ : (RationalFunctions Y)ˣ,
      0 ≤ principalDivisor φ + DivisorWithCoeffs.roundDown ((m : ℝ) • D) - m₀ • H := by
  classical
  haveI : IsIntegral Y := (inferInstance : IsProjectiveVariety k sY).toIsIntegral
  haveI : LocallyOfFiniteType sY :=
    (inferInstance : IsProjectiveVariety k sY).toLocallyOfFiniteType
  haveI : IsProper sY :=
    isProper_of_isProjectiveMorphism sY (inferInstance : IsProjectiveVariety k sY).isProjective
  rcases Nat.eq_zero_or_pos d with rfl | hd1
  · refine ⟨1, 1, le_rfl, le_rfl, 1, fun P => ?_⟩
    exfalso
    have h1 := one_le_topologicalKrullDim_of_specializes
      ((genericPoint_spec Y).specializes (Set.mem_univ P.genericPoint))
      (genericPoint_ne_genericPoint P).symm
    rw [hd] at h1
    exact absurd h1 (by simp)
  have hrel : MMP.Flips.IsRelativelyAmpleCartier sY H :=
    isRelativelyAmpleCartier_of_isAmple sY hH hHa
  have hgp : MMP.IsGrothendieckProjective sY :=
    (isProjective_iff_isProjectiveMorphism_of_isAffine sY).mpr
      (inferInstance : IsProjectiveVariety k sY).isProjective
  obtain ⟨G, hGc, hG0, hGD⟩ := exists_isCartier_isEffective_coeff_le sY hgp hrel D
  obtain ⟨n, ψ, hn, hH'0, hH'c, hH'S⟩ :=
    exists_principalDivisor_add_nsmul_nonneg_coeff_eq_zero hH hHa (D.support ∪ G.support)
  set H' : Divisor Y := principalDivisor ψ + n • H with hH'
  obtain ⟨C, hC, hgrow⟩ := exists_h0_le_h0_sub_add_pow sY inferInstance hd hd1 hGc hH'c
  have key : ∀ m : ℕ, 0 < m →
      ((DivisorWithCoeffs.roundDown ((m : ℝ) • D)).h0 k sY : ℝ) ≤
        ((DivisorWithCoeffs.roundDown ((m : ℝ) • D) - H').h0 k sY : ℝ) +
          C * (m : ℝ) ^ (d - 1) := by
    intro m hm
    have hab := roundDown_smul_le_nsmul hGD m
    have hc' : ∀ P : PrimeDivisor Y, H'.coeff P ≠ 0 →
        (DivisorWithCoeffs.roundDown ((m : ℝ) • D)).coeff P = 0 ∧ (m • G).coeff P = 0 := by
      intro P hP
      have hPS : P ∉ D.support ∪ G.support := fun hmem => hP (hH'S P hmem)
      rw [Finset.mem_union, not_or] at hPS
      have hD0 : D.coeff P = 0 := Finsupp.notMem_support_iff.mp hPS.1
      have hG0' : G.coeff P = 0 := Finsupp.notMem_support_iff.mp hPS.2
      refine ⟨?_, ?_⟩
      · rw [DivisorWithCoeffs.coeff_roundDown, DivisorWithCoeffs.coeff_smul, hD0]
        simp
      · rw [DivisorWithCoeffs.coeff_smul, hG0']
        simp
    have h1 := h0_add_h0_sub_le sY (hGc.nsmul m) hab hH'0 hc'
    have h2 := hgrow m hm
    have h1' : ((DivisorWithCoeffs.roundDown ((m : ℝ) • D)).h0 k sY : ℝ) +
        ((m • G - H').h0 k sY : ℝ) ≤ ((m • G).h0 k sY : ℝ) +
          ((DivisorWithCoeffs.roundDown ((m : ℝ) • D) - H').h0 k sY : ℝ) := mod_cast h1
    linarith
  obtain ⟨m, ⟨hm1, hmgrow⟩, hmC⟩ := hinf.exists_gt ⌈C / c⌉₊
  have hmpos : 0 < m := Nat.zero_lt_of_lt hmC
  have hpos : 0 < (DivisorWithCoeffs.roundDown ((m : ℝ) • D) - H').h0 k sY := by
    by_contra h0
    have h0' : (DivisorWithCoeffs.roundDown ((m : ℝ) • D) - H').h0 k sY = 0 := by omega
    have hk := key m hmpos
    rw [h0'] at hk
    push_cast at hk
    have hmR : C / c < (m : ℝ) := lt_of_le_of_lt (Nat.le_ceil _) (by exact_mod_cast hmC)
    exact false_of_pow_bound hc hd1 hmpos ((div_lt_iff₀ hc).mp hmR) hmgrow (by linarith)
  obtain ⟨σ, hσ⟩ := exists_ne_zero_of_h0_pos sY hpos
  have hz := Divisor.zeroDivisor_nonneg _ σ hσ
  rw [Divisor.zeroDivisor_eq] at hz
  generalize (Divisor.isUnit_sectionToRationalFunctions hσ).unit = φ' at hz
  refine ⟨m, n, hm1, hn, φ' * ψ⁻¹, ?_⟩
  rw [principalDivisor_mul, principalDivisor_inv]
  have e : principalDivisor φ' + -principalDivisor ψ +
      DivisorWithCoeffs.roundDown ((m : ℝ) • D) - n • H =
      principalDivisor φ' + (DivisorWithCoeffs.roundDown ((m : ℝ) • D) - H') := by
    rw [hH']
    abel
  rw [e]
  exact hz

end MMP.Mori.RDivisor
