module
public import MMP.AlgebraicGeometry.Toroidal.LogDerivation.ChartFunctoriality
public import MMP.AlgebraicGeometry.Morphisms.DerivationBaseChangeAux
public import MMP.AlgebraicGeometry.Toroidal.CobordantBlowup.Centre.WeightedSectionIdealSmoothPullback

/-!
# The Euler derivation of a trivial torus factor

Let `(Y, D_Y, f_Y)` be a log smooth `B`-scheme (`IsLogSmoothOver`) over a field `k` of
characteristic zero, and `P = 𝔾ₘ × Y` with the projection `pr : P → Y`, the boundary
`D_P = pr⁻¹(D_Y)` and the morphism `f_Y ∘ pr`; by `IsLogSmoothOver.comp_of_smooth` this is a log
smooth `B`-scheme. Let `t` be the coordinate of `𝔾ₘ = Spec k[t, t⁻¹]`.

Over `pr⁻¹(Spec R) = Spec R[t, t⁻¹]` the Euler derivation `t ∂/∂t`, `E(∑ aₙ tⁿ) = ∑ n aₙ tⁿ`, is
`R`-linear, and these local derivations glue to a global `𝒪_Y`-linear derivation `E` of `𝒪_P` with
`E(t) = t`. It maps `I 𝒪_P` into itself for every ideal sheaf `I ⊆ 𝒪_Y`; for `I = ℐ_{D_Y}` this
says that `E` is a logarithmic derivation (`IsLogDerivation`), and for `I = J_e(K, d)`
(`weightedSectionIdeal`) that `E` preserves `J_e(pr^* K, d) = J_e(K, d) 𝒪_P`.

For a toroidal chart `(V, u, Q, θ, m, φ, ψ)` of `P` (`ToroidalChartOverBase`), the extension `E_U`
of `E` along the étale `φ : U → P` (`Etale.existsUnique_derivation_extension`) again preserves
`I 𝒪_U` for every ideal sheaf `I ⊆ 𝒪_Y`, and in the basis of `φ^* 𝒟_{P/B}` given by the derivations
`∂/∂z_c` and `δ_ℓ` of `ToroidalChartOverBase.exists_basis_pullback_logDerivations` it reads
`E_U = ∑_c E_U(z_c) ∂/∂z_c + ∑_ℓ b_ℓ δ_ℓ`.

## Main results

* `IsLogSmoothOver.exists_eulerDerivation_torus_prod`: there is an `𝒪_Y`-linear derivation `E` of
  `𝒪_P` with `E(t) = t` preserving `I 𝒪_P` for every ideal sheaf `I ⊆ 𝒪_Y`, and on every toroidal
  chart of `P` its extension `E_U` preserves `I 𝒪_U` and decomposes as
  `E_U = ∑_c E_U(z_c) ∂/∂z_c + ∑_ℓ b_ℓ δ_ℓ`.

## Implementation notes

* `𝔾ₘ` is `Spec k[T, T⁻¹]` as an object of `Over (Spec k)` (the convention of
  `IsToroidalCentre.of_comap_snd_torus`), `P` is the cartesian product `𝔾ₘ ⊗ Y` in `Over (Spec k)`
  (the fibre product over `Spec k`), `pr` is `CartesianMonoidalCategory.snd`, and `t` is the
  pullback along `CartesianMonoidalCategory.fst` of the global section `T` of `𝔾ₘ`. The boundary of
  `P` is the reduced preimage `(D_Y.comap pr).radical`, the boundary of
  `IsLogSmoothOver.comp_of_smooth`.
* A derivation of `𝒪_P` relative to `B` is
  `(PresheafOfModulesOfCommRing.unit P.presheaf).Derivation (pr ≫ f_Y).c`; it is `𝒪_Y`-linear when
  it kills the sections `pr.app V a` pulled back from `Y`. The formula `E(∑ aₙ tⁿ) = ∑ n aₙ tⁿ` is
  the consequence of `𝒪_Y`-linearity and `E(t) = t` under the Leibniz rule, and these two
  properties determine `E`, since locally the sections of `𝒪_P` are Laurent polynomials in `t` over
  those of `𝒪_Y`.
* `I 𝒪_P` is the scheme-theoretic preimage `I.comap pr`, and "`E(I 𝒪_P) ⊆ I 𝒪_P`" is
  `IsLogDerivation (I.comap pr) E`. The ideals of sections are treated for every weight `e ∈ ℤ`,
  not only for `e = 1`.
* The extension `E_U` is any derivation of `𝒪_U` with `E_U(a ∘ φ) = E(a) ∘ φ`; it exists and is
  unique by `Etale.existsUnique_derivation_extension`.
* The derivations `∂/∂z_c` and `δ_ℓ` of the chart are the derivations of `𝒪_U` relative to `B` with
  `∂z_{c'}/∂z_c = δ_{cc'}`, `∂χ^q/∂z_c = 0`, `δ_ℓ(χ^q) = ℓ(q) χ^q` and `δ_ℓ(z_c) = 0`; these values
  characterise them. The `ℓ` run over a basis of `L = Hom_ℤ(Qᵍᵖ / θᵍᵖ(ℤ^r), k)`, and the
  decomposition holds as an identity of derivations over every open of `U`.
* [Wło] works over `ℂ`; here `k` is any field of characteristic zero.

## References

* [Wło] J. Włodarczyk, *Functorial resolution except for toroidal locus. Toroidal compactification*
* [ATW20] D. Abramovich, M. Temkin, J. Włodarczyk, *Relative desingularization and principalization
  of ideals*, arXiv:2003.03659
-/

open CategoryTheory CategoryTheory.Limits MonoidalCategory CartesianMonoidalCategory
  AlgebraicGeometry Opposite LaurentPolynomial

universe u

namespace MMP

namespace EulerAux

/-- The monoid homomorphism `n ↦ Tⁿ + n Tⁿ ε` into the dual numbers over `k[T, T⁻¹]`. -/
private noncomputable def dualMon (k : Type u) [Field k] :
    Multiplicative ℤ →* TrivSqZeroExt k[T;T⁻¹] k[T;T⁻¹] where
  toFun n := TrivSqZeroExt.inl (T (Multiplicative.toAdd n)) +
    TrivSqZeroExt.inr ((Multiplicative.toAdd n : ℤ) • T (Multiplicative.toAdd n))
  map_one' := by
    refine TrivSqZeroExt.ext ?_ ?_
    · simp only [toAdd_one, TrivSqZeroExt.fst_add, TrivSqZeroExt.fst_inl, TrivSqZeroExt.fst_inr,
        add_zero, TrivSqZeroExt.fst_one]
      exact T_zero
    · simp
  map_mul' a b := by
    refine TrivSqZeroExt.ext ?_ ?_
    · simp only [toAdd_mul, TrivSqZeroExt.fst_mul, TrivSqZeroExt.fst_add, TrivSqZeroExt.fst_inl,
        TrivSqZeroExt.fst_inr, add_zero]
      exact T_add _ _
    · simp only [toAdd_mul, TrivSqZeroExt.snd_mul, TrivSqZeroExt.snd_add, TrivSqZeroExt.snd_inl,
        TrivSqZeroExt.snd_inr, TrivSqZeroExt.fst_add, TrivSqZeroExt.fst_inl,
        TrivSqZeroExt.fst_inr, smul_eq_mul, zero_add, add_zero, T_add, add_smul]
      simp only [MulOpposite.op_zero, smul_zero, zero_add, add_zero,
        MulOpposite.smul_eq_mul_unop, MulOpposite.unop_op]
      rw [mul_smul_comm, smul_mul_assoc, add_comm]

private noncomputable def dualAlg (k : Type u) [Field k] :
    k[T;T⁻¹] →ₐ[k] TrivSqZeroExt k[T;T⁻¹] k[T;T⁻¹] :=
  AddMonoidAlgebra.lift k _ ℤ (dualMon k)

private theorem dualAlg_single (k : Type u) [Field k] (n : ℤ) (a : k) :
    dualAlg k (AddMonoidAlgebra.single n a) = a • dualMon k (Multiplicative.ofAdd n) := by
  simp only [dualAlg]
  exact AddMonoidAlgebra.lift_single _ _ _

private theorem dualAlg_T (k : Type u) [Field k] (n : ℤ) :
    dualAlg k (T n) = TrivSqZeroExt.inl (T n) + TrivSqZeroExt.inr (n • T n) := by
  have := dualAlg_single k n 1
  rw [one_smul] at this
  exact this

private theorem fst_dualAlg (k : Type u) [Field k] (f : k[T;T⁻¹]) : (dualAlg k f).fst = f := by
  induction f using AddMonoidAlgebra.induction_linear with
  | zero => simp
  | add f g hf hg => simp [hf, hg]
  | single n a =>
    rw [dualAlg_single]
    simp only [TrivSqZeroExt.fst_smul, dualMon, MonoidHom.coe_mk, OneHom.coe_mk, toAdd_ofAdd,
      TrivSqZeroExt.fst_add, TrivSqZeroExt.fst_inl, TrivSqZeroExt.fst_inr, add_zero]
    show a • AddMonoidAlgebra.single n 1 = _
    rw [AddMonoidAlgebra.smul_single, smul_eq_mul, mul_one]

/-- The Euler derivation `T d/dT` of `k[T, T⁻¹]`. -/
private noncomputable def eulerDer (k : Type u) [Field k] : Derivation k k[T;T⁻¹] k[T;T⁻¹] :=
  Derivation.mk' { toFun := fun f => (dualAlg k f).snd
                   map_add' := fun a b => by simp
                   map_smul' := fun c a => by simp } (fun a b => by
    simp only [LinearMap.coe_mk, AddHom.coe_mk, map_mul, TrivSqZeroExt.snd_mul, fst_dualAlg]
    simp [mul_comm, add_comm])

private theorem eulerDer_algebraMap (k : Type u) [Field k] (a : k) :
    eulerDer k (algebraMap k k[T;T⁻¹] a) = 0 :=
  (eulerDer k).map_algebraMap a

private theorem eulerDer_T (k : Type u) [Field k] (n : ℤ) : eulerDer k (T n) = n • T n := by
  show (dualAlg k (T n)).snd = _
  rw [dualAlg_T]
  simp

/-- Transport of an additive Leibniz map along a ring isomorphism, as a `ℤ`-derivation. -/
private noncomputable def transportDer {R A : Type*} [CommRing R] [CommRing A] (e : R ≃+* A)
    (D : A → A) (hadd : ∀ a b, D (a + b) = D a + D b) (h0 : D 0 = 0)
    (hmul : ∀ a b, D (a * b) = a * D b + b * D a) : Derivation ℤ R R :=
  Derivation.mk' (AddMonoidHom.toIntLinearMap
    { toFun := fun x => e.symm (D (e x))
      map_zero' := by simp [h0]
      map_add' := fun a b => by simp [hadd] }) (fun a b => by
    show e.symm (D (e (a * b))) = a * e.symm (D (e b)) + b * e.symm (D (e a))
    rw [map_mul, hmul, map_add, map_mul, map_mul]
    simp)

/-- The Euler derivation transported to the global sections of `𝔾ₘ`. -/
private noncomputable def eulerDerTop (k : Type u) [Field k] :
    Derivation ℤ Γ(Spec (.of k[T;T⁻¹]), ⊤) Γ(Spec (.of k[T;T⁻¹]), ⊤) :=
  transportDer (Scheme.ΓSpecIso (.of k[T;T⁻¹])).commRingCatIsoToRingEquiv (eulerDer k)
    (map_add _) (map_zero _) (fun a b => by simpa using (eulerDer k).leibniz a b)

private theorem eulerDerTop_apply (k : Type u) [Field k] (x : Γ(Spec (.of k[T;T⁻¹]), ⊤)) :
    eulerDerTop k x = (Scheme.ΓSpecIso (.of k[T;T⁻¹])).inv
      (eulerDer k ((Scheme.ΓSpecIso (.of k[T;T⁻¹])).hom x)) := rfl

private theorem eulerDerTop_T (k : Type u) [Field k] :
    eulerDerTop k ((Scheme.ΓSpecIso (.of k[T;T⁻¹])).inv (T 1)) =
      (Scheme.ΓSpecIso (.of k[T;T⁻¹])).inv (T 1) := by
  rw [eulerDerTop_apply]
  have h1 : (Scheme.ΓSpecIso (.of k[T;T⁻¹])).hom ((Scheme.ΓSpecIso (.of k[T;T⁻¹])).inv (T 1))
      = T 1 := by
    rw [← CommRingCat.comp_apply]; simp
  rw [h1, eulerDer_T]
  simp

private theorem eulerDerTop_kill (k : Type u) [Field k] (z : Γ(Spec (.of k), ⊤)) :
    eulerDerTop k ((Spec (.of k[T;T⁻¹]) ↘ Spec (.of k)).appLE ⊤ ⊤ (by simp) z) = 0 := by
  rw [eulerDerTop_apply]
  have h1 : (Scheme.ΓSpecIso (.of k[T;T⁻¹])).hom
      ((Spec (.of k[T;T⁻¹]) ↘ Spec (.of k)).appLE ⊤ ⊤ (by simp) z) =
      algebraMap k k[T;T⁻¹] ((Scheme.ΓSpecIso (.of k)).hom z) := by
    have e1 : (Spec (.of k[T;T⁻¹]) ↘ Spec (.of k)) =
        Spec.map (CommRingCat.ofHom (algebraMap k k[T;T⁻¹])) := rfl
    rw [e1]
    have e2 : (Spec.map (CommRingCat.ofHom (algebraMap k k[T;T⁻¹]))).appLE ⊤ ⊤ (by simp) =
        (Spec.map (CommRingCat.ofHom (algebraMap k k[T;T⁻¹]))).appTop := by
      simp [Scheme.Hom.appLE]; rfl
    rw [e2]
    have := Scheme.ΓSpecIso_naturality (CommRingCat.ofHom (algebraMap k k[T;T⁻¹]))
    have h := congrArg (fun f => f.hom z) this
    simp only [CommRingCat.comp_apply, CommRingCat.hom_comp, RingHom.comp_apply,
      CommRingCat.hom_ofHom] at h
    exact h
  rw [h1, eulerDer_algebraMap]
  simp

private theorem euler_exists_aux {k : Type u} [Field k] {Y : Scheme.{u}} (g : Y ⟶ Spec (.of k)) :
    ∃ D : (PresheafOfModulesOfCommRing.unit
        ((((Spec (.of k[T;T⁻¹])).asOver (Spec (.of k))) ⊗ Over.mk g).left).presheaf).Derivation
        (snd ((Spec (.of k[T;T⁻¹])).asOver (Spec (.of k))) (Over.mk g)).left.c,
      D.d (X := op ⊤) ((fst ((Spec (.of k[T;T⁻¹])).asOver (Spec (.of k))) (Over.mk g)).left.appTop
        ((Scheme.ΓSpecIso (.of k[T;T⁻¹])).inv (T 1))) =
      (fst ((Spec (.of k[T;T⁻¹])).asOver (Spec (.of k))) (Over.mk g)).left.appTop
        ((Scheme.ΓSpecIso (.of k[T;T⁻¹])).inv (T 1)) := by
  have H : IsPullback (fst ((Spec (.of k[T;T⁻¹])).asOver (Spec (.of k))) (Over.mk g)).left
      (snd ((Spec (.of k[T;T⁻¹])).asOver (Spec (.of k))) (Over.mk g)).left
      ((Spec (.of k[T;T⁻¹])).asOver (Spec (.of k))).hom g := by
    rw [Over.fst_left, Over.snd_left]
    exact IsPullback.of_hasPullback _ _
  haveI : IsAffine ((Spec (.of k[T;T⁻¹])).asOver (Spec (.of k))).left :=
    inferInstanceAs (IsAffine (Spec (.of k[T;T⁻¹])))
  have hL := Helpers_lem_tzn1_log_derivations_chart_base_change.localData H
    (eulerDerTop k : Derivation ℤ Γ(((Spec (.of k[T;T⁻¹])).asOver (Spec (.of k))).left, ⊤)
      Γ(((Spec (.of k[T;T⁻¹])).asOver (Spec (.of k))).left, ⊤))
    (fun z => eulerDerTop_kill k z)
  obtain ⟨D, hD⟩ :=
    Helpers_lem_tzn1_log_derivations_chart_base_change.exists_derivation_of_localData hL
  exact ⟨D, (hD _).trans (congrArg _ (eulerDerTop_T k))⟩

/-- A derivation preserving an ideal sheaf `J` preserves its radical, when the rings of sections
are `ℚ`-algebras. -/
private theorem isLogDerivation_radical {W B : Scheme.{u}} {f : W ⟶ B} (J : W.IdealSheafData)
    (δ : (PresheafOfModulesOfCommRing.unit W.presheaf).Derivation f.c)
    (hδ : IsLogDerivation J δ) (hQ : ∀ V : W.Opens, Nonempty (Algebra ℚ Γ(W, V))) :
    IsLogDerivation J.radical δ := by
  intro V a ha
  rw [Scheme.IdealSheafData.radical_ideal] at ha ⊢
  letI := (hQ V.1).some
  let Dz : _root_.Derivation ℤ Γ(W, V.1) Γ(W, V.1) :=
    Derivation.mk' (δ.d (X := op V.1)).toIntLinearMap
      (fun a b => δ.d_mul (X := op V.1) a b)
  exact MMP.Derivation.map_mem_radical Dz (J.ideal V) (fun x hx => hδ V x hx) ha

/-- The rings of sections of a scheme over a field of characteristic zero are `ℚ`-algebras. -/
private theorem nonempty_ratAlgebra {k : Type u} [Field k] [CharZero k] {W : Scheme.{u}}
    (h : W ⟶ Spec (.of k)) (V : W.Opens) : Nonempty (Algebra ℚ Γ(W, V)) :=
  ⟨RingHom.toAlgebra
    ((h.appLE ⊤ V (by simp)).hom.comp ((Scheme.ΓSpecIso (.of k)).inv.hom.comp (Rat.castHom k)))⟩

private theorem smooth_laurent (k : Type u) [Field k] : Algebra.Smooth k k[T;T⁻¹] := by
  haveI : Algebra.Smooth k (MvPolynomial PUnit.{u+1} k) := inferInstance
  haveI : Algebra.Smooth k (Polynomial k) :=
    Algebra.Smooth.of_equiv (MvPolynomial.pUnitAlgEquiv k)
  haveI : IsLocalization.Away (Polynomial.X : Polynomial k) k[T;T⁻¹] := inferInstance
  haveI : Algebra.Smooth (Polynomial k) k[T;T⁻¹] :=
    Algebra.Smooth.of_isLocalization_Away (Polynomial.X : Polynomial k)
  haveI : IsScalarTower k (Polynomial k) k[T;T⁻¹] := by
    refine IsScalarTower.of_algebraMap_eq fun x => ?_
    simp
  exact Algebra.Smooth.comp k (Polynomial k) k[T;T⁻¹]

private theorem smooth_spec_laurent (k : Type u) [Field k] :
    Smooth (Spec.map (CommRingCat.ofHom (algebraMap k k[T;T⁻¹]))) := by
  haveI := smooth_laurent k
  rw [HasRingHomProperty.Spec_iff (P := @Smooth)]
  exact (RingHom.smooth_algebraMap (R := k) (S := k[T;T⁻¹])).2 this

private theorem smooth_snd {k : Type u} [Field k] {Y : Scheme.{u}} (g : Y ⟶ Spec (.of k)) :
    Smooth (snd ((Spec (.of k[T;T⁻¹])).asOver (Spec (.of k))) (Over.mk g)).left := by
  rw [Over.snd_left]
  haveI : Smooth ((Spec (.of k[T;T⁻¹])).asOver (Spec (.of k))).hom := smooth_spec_laurent k
  infer_instance

/-- Restriction of a derivation of `𝒪_U` to an open `U₁ ⊆ U`. -/
private theorem exists_restrict_app {U S : Scheme.{u}} (U₁ : U.Opens) (h : U ⟶ S)
    (D : (PresheafOfModulesOfCommRing.unit U.presheaf).Derivation h.c) :
    ∃ R : (PresheafOfModulesOfCommRing.unit U₁.toScheme.presheaf).Derivation (U₁.ι ≫ h).c,
      (∀ (Y : U.Opens) (a : Γ(U, Y)),
        R.d (X := op (U₁.ι ⁻¹ᵁ Y)) (U₁.ι.app Y a) = U₁.ι.app Y (D.d (X := op Y) a)) ∧
      ∀ (V : U₁.toScheme.Opens) (s : Γ(U₁.toScheme, V)),
        R.d (X := op V) s =
          (U₁.ι.appIso V).hom (D.d (X := op (U₁.ι ''ᵁ V)) ((U₁.ι.appIso V).inv s)) := by
  obtain ⟨R, hR, -⟩ := Etale.existsUnique_derivation_extension U₁.ι h D
  refine ⟨R, hR, fun V s => ?_⟩
  have h1 := hR (U₁.ι ''ᵁ V) ((U₁.ι.appIso V).inv s)
  have e1 : (U₁.ι.appIso V).hom ((U₁.ι.appIso V).inv s) = s :=
    Iso.inv_hom_id_apply _ _
  generalize (U₁.ι.appIso V).inv s = a at h1 e1
  subst e1
  rw [Scheme.Hom.appIso_hom, CommRingCat.comp_apply]
  erw [R.d_map, h1]
  rfl

/-- The linear combination `∑ a_κ D_κ` of derivations of `𝒪_X` with coefficients global sections
of `𝒪_X`. -/
private noncomputable def lincomb {X S : Scheme.{u}} (g : X ⟶ S) {κ : Type*} [Fintype κ]
    (a : κ → Γ(X, ⊤))
    (D : κ → (PresheafOfModulesOfCommRing.unit X.presheaf).Derivation g.c) :
    (PresheafOfModulesOfCommRing.unit X.presheaf).Derivation g.c where
  d {Y} := AddMonoidHom.mk' (fun s => ∑ k, (X.presheaf.map (homOfLE le_top : Y.unop ⟶ ⊤).op (a k)) •
      (D k).d (X := Y) s) (fun s t => by
    simp [smul_add, Finset.sum_add_distrib])
  d_mul {Y} s t := by
    simp only [AddMonoidHom.mk'_apply]
    simp only [PresheafOfModulesOfCommRing.Derivation.d_mul, smul_add, Finset.sum_add_distrib,
      Finset.smul_sum]
    congr 1 <;> refine Finset.sum_congr rfl fun k _ => smul_comm _ _ _
  d_map {Y Y'} h s := by
    simp only [AddMonoidHom.mk'_apply, map_sum]
    refine Finset.sum_congr rfl fun k _ => ?_
    have h3 : X.presheaf.map h (X.presheaf.map (homOfLE le_top : Y.unop ⟶ ⊤).op (a k)) =
       X.presheaf.map (homOfLE le_top : Y'.unop ⟶ ⊤).op (a k) := by
      rw [← CommRingCat.comp_apply, ← X.presheaf.map_comp]; rfl
    rw [(D k).d_map h s]
    erw [PresheafOfModules.map_smul (PresheafOfModulesOfCommRing.unit X.presheaf)]
    exact congrArg (fun r => r • _) h3.symm
  d_app {Y} t := by
    simp only [AddMonoidHom.mk'_apply]
    refine Finset.sum_eq_zero fun k _ => ?_
    rw [(D k).d_app t, smul_zero]

private theorem lincomb_d {X S : Scheme.{u}} (g : X ⟶ S) {κ : Type*} [Fintype κ]
    (a : κ → Γ(X, ⊤))
    (D : κ → (PresheafOfModulesOfCommRing.unit X.presheaf).Derivation g.c)
    (Y : X.Opens) (s : Γ(X, Y)) :
    (lincomb g a D).d (X := op Y) s =
      ∑ k, X.presheaf.map (homOfLE le_top : Y ⟶ ⊤).op (a k) • (D k).d (X := op Y) s := rfl

private theorem res_top {X : Scheme.{u}} (a : Γ(X, ⊤)) :
    X.presheaf.map (homOfLE le_top : (⊤ : X.Opens) ⟶ ⊤).op a = a := by
  have : (homOfLE le_top : (⊤ : X.Opens) ⟶ ⊤).op = 𝟙 _ := rfl
  rw [this]
  erw [X.presheaf.map_id]
  rfl

private theorem lincomb_top_eval {X S : Scheme.{u}} (g : X ⟶ S) {m : ℕ} {ι : Type*} [Fintype ι]
    (ca : Fin m → Γ(X, ⊤)) (ce : ι → Γ(X, ⊤))
    (dz : Fin m → (PresheafOfModulesOfCommRing.unit X.presheaf).Derivation g.c)
    (dℓ : ι → (PresheafOfModulesOfCommRing.unit X.presheaf).Derivation g.c)
    (z : Fin m → Γ(X, ⊤))
    (h1 : ∀ j l, (dz j).d (X := op ⊤) (z l) = if j = l then (1 : Γ(X, ⊤)) else 0)
    (h4 : ∀ i j, (dℓ i).d (X := op ⊤) (z j) = 0) (j : Fin m) :
    (lincomb g (Sum.elim ca ce) (Sum.elim dz dℓ)).d (X := op ⊤) (z j) = ca j := by
  rw [lincomb_d, Fintype.sum_sum_type]
  simp only [Sum.elim_inl, Sum.elim_inr, res_top, h1, h4, smul_ite, smul_zero, smul_eq_mul,
    mul_one, Finset.sum_ite_eq', Finset.mem_univ, if_true, Finset.sum_const_zero, add_zero]
  rw [Finset.sum_eq_single j]
  · rw [if_pos rfl]
    show ca j * (1 : Γ(X, ⊤)) = ca j
    exact mul_one _
  · intro x _ hx
    simp only [hx, if_false]
    show ca x * (0 : Γ(X, ⊤)) = 0
    exact mul_zero _
  · simp

/-- A derivation of `𝒪_U` extending `E` along an étale `φ`, which on pullbacks is a combination of
derivations with global coefficients, is that combination. -/
private theorem eq_lincomb_of_extends {W B U : Scheme.{u}} {f : W ⟶ B}
    (E : (PresheafOfModulesOfCommRing.unit W.presheaf).Derivation f.c) (φ : U ⟶ W) [Etale φ]
    (EU : (PresheafOfModulesOfCommRing.unit U.presheaf).Derivation (φ ≫ f).c)
    (hEU : ∀ (V : W.Opens) (a : Γ(W, V)),
      EU.d (X := op (φ ⁻¹ᵁ V)) (φ.app V a) = φ.app V (E.d (X := op V) a))
    {κ : Type*} [Fintype κ] (a : κ → Γ(U, ⊤))
    (D : κ → (PresheafOfModulesOfCommRing.unit U.presheaf).Derivation (φ ≫ f).c)
    (hgen : ∀ (V : W.Opens) (s : Γ(W, V)), φ.app V (E.d (X := op V) s) =
      ∑ k, U.presheaf.map (homOfLE le_top : φ ⁻¹ᵁ V ⟶ ⊤).op (a k) •
        (D k).d (X := op (φ ⁻¹ᵁ V)) (φ.app V s)) :
    EU = lincomb (φ ≫ f) a D := by
  obtain ⟨δU, -, hu⟩ := Etale.existsUnique_derivation_extension φ f E
  have h1 : EU = δU := hu EU hEU
  have h2 : lincomb (φ ≫ f) a D = δU := hu _ (fun V s => by
    rw [lincomb_d, ← hgen])
  rw [h1, h2]

/-- A derivation `E` of `𝒪_W` whose pullback along `φ` is, over every open of the form
`ι ''ᵁ V'` with `ι : ⊤ ⟶ W`, a combination of derivations with coefficients `a`, `e` is such a
combination over every open of `W`, with the coefficients restricted to `⊤`. -/
private theorem coeff_decomposition_of_top {W B U : Scheme.{u}} {f : W ⟶ B}
    (E : (PresheafOfModulesOfCommRing.unit W.presheaf).Derivation f.c) (φ : U ⟶ W)
    {κ₁ κ₂ : Type*} [Fintype κ₁] [Fintype κ₂]
    (a : κ₁ → Γ(U, φ ⁻¹ᵁ (⊤ : W.Opens))) (e : κ₂ → Γ(U, φ ⁻¹ᵁ (⊤ : W.Opens)))
    (dz : κ₁ → (PresheafOfModulesOfCommRing.unit U.presheaf).Derivation (φ ≫ f).c)
    (dℓ : κ₂ → (PresheafOfModulesOfCommRing.unit U.presheaf).Derivation (φ ≫ f).c)
    (hle : (⊤ : U.Opens) ≤ φ ⁻¹ᵁ (⊤ : W.Opens)) (ca : κ₁ → Γ(U, ⊤)) (ce : κ₂ → Γ(U, ⊤))
    (hca : ∀ j, ca j = U.presheaf.map (homOfLE hle).op (a j))
    (hce : ∀ i, ce i = U.presheaf.map (homOfLE hle).op (e i))
    (hΩ : ∀ (V' : (⊤ : W.Opens).toScheme.Opens) (s : Γ(W, (⊤ : W.Opens).ι ''ᵁ V')),
      φ.app _ (E.d (X := op ((⊤ : W.Opens).ι ''ᵁ V')) s) =
        ∑ j, U.presheaf.map (homOfLE (φ.preimage_mono ((⊤ : W.Opens).ι_image_le V'))).op
              (a j) • (dz j).d (X := op (φ ⁻¹ᵁ ((⊤ : W.Opens).ι ''ᵁ V'))) (φ.app _ s) +
          ∑ i, U.presheaf.map (homOfLE (φ.preimage_mono ((⊤ : W.Opens).ι_image_le V'))).op
              (e i) • (dℓ i).d (X := op (φ ⁻¹ᵁ ((⊤ : W.Opens).ι ''ᵁ V'))) (φ.app _ s)) :
    ∀ (V : W.Opens) (s : Γ(W, V)), φ.app V (E.d (X := op V) s) =
      ∑ k : κ₁ ⊕ κ₂, U.presheaf.map (homOfLE le_top : φ ⁻¹ᵁ V ⟶ ⊤).op
        (Sum.elim ca ce k) • (Sum.elim dz dℓ k).d (X := op (φ ⁻¹ᵁ V)) (φ.app V s) := by
  have hcoef : ∀ (Ω : W.Opens) (h : φ ⁻¹ᵁ Ω ≤ φ ⁻¹ᵁ (⊤ : W.Opens))
      (x : Γ(U, φ ⁻¹ᵁ (⊤ : W.Opens))),
      U.presheaf.map (homOfLE le_top : φ ⁻¹ᵁ Ω ⟶ ⊤).op
        (U.presheaf.map (homOfLE hle).op x) = U.presheaf.map (homOfLE h).op x := by
    intro Ω h x
    rw [← CommRingCat.comp_apply, ← U.presheaf.map_comp]
    rfl
  have hΩ' : ∀ (Ω : W.Opens), (∃ V' : (⊤ : W.Opens).toScheme.Opens,
      Ω = (⊤ : W.Opens).ι ''ᵁ V') → ∀ s : Γ(W, Ω),
      φ.app Ω (E.d (X := op Ω) s) =
        ∑ k : κ₁ ⊕ κ₂, U.presheaf.map (homOfLE le_top : φ ⁻¹ᵁ Ω ⟶ ⊤).op
          (Sum.elim ca ce k) • (Sum.elim dz dℓ k).d (X := op (φ ⁻¹ᵁ Ω)) (φ.app Ω s) := by
    rintro Ω ⟨V', rfl⟩ s
    rw [hΩ V' s, Fintype.sum_sum_type]
    simp only [Sum.elim_inl, Sum.elim_inr, hca, hce]
    exact congrArg₂ (· + ·)
      (Finset.sum_congr rfl fun j _ => congrArg (· • _) (hcoef _ _ _).symm)
      (Finset.sum_congr rfl fun i _ => congrArg (· • _) (hcoef _ _ _).symm)
  intro V s
  refine hΩ' V ⟨(⊤ : W.Opens).ι ⁻¹ᵁ V, ?_⟩ s
  rw [Scheme.Hom.image_preimage_eq_opensRange_inf, Scheme.Opens.opensRange_ι]
  exact (top_inf_eq V).symm

/-- The Euler derivation `t ∂/∂t` of `𝔾ₘ × Y`, which is `𝒪_Y`-linear, satisfies `E(t) = t` and
preserves `I 𝒪_{𝔾ₘ × Y}` for every ideal sheaf `I` on `Y`. -/
private theorem exists_eulerDerivation_log {k : Type u} [Field k] {B Y : Scheme.{u}}
    (sB : B ⟶ Spec (.of k)) (fY : Y ⟶ B) :
    let P : Scheme.{u} :=
      ((Spec (.of k[T;T⁻¹])).asOver (Spec (.of k)) ⊗ Over.mk (fY ≫ sB)).left
    let pr : P ⟶ Y := (snd ((Spec (.of k[T;T⁻¹])).asOver (Spec (.of k)))
      (Over.mk (fY ≫ sB))).left
    let t : Γ(P, ⊤) := (fst ((Spec (.of k[T;T⁻¹])).asOver (Spec (.of k)))
      (Over.mk (fY ≫ sB))).left.appTop ((Scheme.ΓSpecIso (.of k[T;T⁻¹])).inv (T 1))
    ∃ E : (PresheafOfModulesOfCommRing.unit P.presheaf).Derivation (pr ≫ fY).c,
      (∀ (V : Y.Opens) (a : Γ(Y, V)), E.d (X := op (pr ⁻¹ᵁ V)) (pr.app V a) = 0) ∧
      E.d (X := op ⊤) t = t ∧ ∀ I : Y.IdealSheafData, IsLogDerivation (I.comap pr) E := by
  intro P pr t
  obtain ⟨D, hDt⟩ := euler_exists_aux (fY ≫ sB)
  let E : (PresheafOfModulesOfCommRing.unit P.presheaf).Derivation (pr ≫ fY).c :=
    { d := D.d
      d_mul := D.d_mul
      d_map := D.d_map
      d_app := fun {X} a => D.d_app (fY.c.app X a) }
  have hker : ∀ (V : Y.Opens) (a : Γ(Y, V)), E.d (X := op (pr ⁻¹ᵁ V)) (pr.app V a) = 0 :=
    fun V a => D.d_app a
  let Z0 : (PresheafOfModulesOfCommRing.unit Y.presheaf).Derivation fY.c :=
    { d := 0
      d_mul := fun a b => by simp
      d_map := fun f x => by simp; rfl
      d_app := fun a => by simp }
  refine ⟨E, hker, hDt, fun I => ?_⟩
  exact Etale.derivation_d_mem_ideal_comap pr fY Z0 I
    (fun V a _ => by
      show (0 : Γ(Y, V.1)) ∈ I.ideal V
      exact Ideal.zero_mem _) E
    (fun V a => (hker V a).trans (by
      show (0 : Γ(P, pr ⁻¹ᵁ V)) = pr.app V 0
      rw [map_zero]))

end EulerAux

/-- **The Euler derivation of a trivial torus factor.** Let `(Y, D_Y, f_Y)` be a log smooth
`B`-scheme and `pr : 𝔾ₘ × Y ⟶ Y` the projection, the product carrying the boundary
`pr⁻¹(D_Y)_red` and the morphism `f_Y ∘ pr`, and let `t` be the coordinate of `𝔾ₘ`. There is an
`𝒪_Y`-linear derivation `E = t ∂/∂t` of `𝒪_{𝔾ₘ × Y}` relative to `B` with `E(t) = t` which is
logarithmic and maps `I 𝒪_{𝔾ₘ × Y}` into itself for every ideal sheaf `I` on `Y`, in particular
`J_e(pr^* K, d)` for every `K`, `d ≥ 1` and `e`. For every toroidal chart `φ : U ⟶ 𝔾ₘ × Y`, the
extension `E_U` of `E` to `U` maps `I 𝒪_U` and `J_e(pr^* K, d) 𝒪_U` into themselves, and
`E_U = ∑_c E_U(z_c) ∂/∂z_c + ∑_i b_i δ_{ℓ_i}` for every basis `(ℓ_i)` of `L` and some
`b_i ∈ 𝒪(U)`. -/
@[mmp "lem_tzn1_al_centre_descends_euler"]
public theorem IsLogSmoothOver.exists_eulerDerivation_torus_prod {k : Type u} [Field k]
    [CharZero k] {B Y : Scheme.{u}} {sB : B ⟶ Spec (.of k)} {DB : Mori.Divisor B} {fY : Y ⟶ B}
    {DY : Y.IdealSheafData} (hY : IsLogSmoothOver sB DB fY DY) :
    let P : Scheme.{u} :=
      ((Spec (.of k[T;T⁻¹])).asOver (Spec (.of k)) ⊗ Over.mk (fY ≫ sB)).left
    let pr : P ⟶ Y := (snd ((Spec (.of k[T;T⁻¹])).asOver (Spec (.of k)))
      (Over.mk (fY ≫ sB))).left
    let t : Γ(P, ⊤) := (fst ((Spec (.of k[T;T⁻¹])).asOver (Spec (.of k)))
      (Over.mk (fY ≫ sB))).left.appTop ((Scheme.ΓSpecIso (.of k[T;T⁻¹])).inv (T 1))
    ∃ E : (PresheafOfModulesOfCommRing.unit P.presheaf).Derivation (pr ≫ fY).c,
      (∀ (V : Y.Opens) (a : Γ(Y, V)), E.d (X := op (pr ⁻¹ᵁ V)) (pr.app V a) = 0) ∧
      E.d (X := op ⊤) t = t ∧
      IsLogDerivation (DY.comap pr).radical E ∧
      (∀ I : Y.IdealSheafData, IsLogDerivation (I.comap pr) E) ∧
      (∀ (K : Y.IdealSheafData) {d : ℕ}, 0 < d → ∀ e : ℤ,
        IsLogDerivation (weightedSectionIdeal (K.comap pr) d e) E) ∧
      ∀ {w : P} (c : ToroidalChartOverBase sB DB (pr ≫ fY) (DY.comap pr).radical w)
        (EU : (PresheafOfModulesOfCommRing.unit c.U.presheaf).Derivation (c.φ ≫ pr ≫ fY).c),
        (∀ (V : P.Opens) (a : Γ(P, V)),
          EU.d (X := op (c.φ ⁻¹ᵁ V)) (c.φ.app V a) = c.φ.app V (E.d (X := op V) a)) →
        let χ : c.Q → Γ(c.U, ⊤) := fun q ↦
          (c.ψ ≫ (𝔸(ULift.{u} (Fin c.m); _) ↘ _) ≫ pullback.snd
            (c.V.toScheme.toSpecΓ ≫ Spec.map (CommRingCat.ofHom
              (MvPolynomial.eval₂Hom ((Scheme.ΓSpecIso (.of k)).inv ≫ (c.V.ι ≫ sB).appTop).hom
                fun i : ULift.{u} (Fin c.r) ↦ c.V.topIso.inv (c.u i.down)) :
                CommRingCat.of (AddMonoidAlgebra k (ULift.{u} (Fin c.r) →₀ ℕ)) ⟶
                  Γ(c.V.toScheme, ⊤)))
            (Spec.map (CommRingCat.ofHom (AddMonoidAlgebra.mapDomainRingHom k c.θ)))).appTop
            ((Scheme.ΓSpecIso (.of (AddMonoidAlgebra k c.Q))).inv (AddMonoidAlgebra.of' k c.Q q))
        let z : Fin c.m → Γ(c.U, ⊤) := fun j ↦ c.ψ.appTop (AffineSpace.coord _ ⟨j⟩)
        let const : k → Γ(c.U, ⊤) := fun a ↦
          (c.φ ≫ (pr ≫ fY) ≫ sB).appTop ((Scheme.ΓSpecIso (.of k)).inv a)
        let G := Algebra.GrothendieckAddGroup c.Q ⧸
          (Algebra.GrothendieckAddGroup.lift
            ((Algebra.GrothendieckAddGroup.of (M := c.Q)).comp c.θ)).range
        (∀ I : Y.IdealSheafData, IsLogDerivation ((I.comap pr).comap c.φ) EU) ∧
        (∀ (K : Y.IdealSheafData) {d : ℕ}, 0 < d → ∀ e : ℤ,
          IsLogDerivation ((weightedSectionIdeal (K.comap pr) d e).comap c.φ) EU) ∧
        ∀ {ι : Type u} [Fintype ι] (b : Module.Basis ι k (G →+ k))
          (dz : Fin c.m →
            (PresheafOfModulesOfCommRing.unit c.U.presheaf).Derivation (c.φ ≫ pr ≫ fY).c)
          (dℓ : ι →
            (PresheafOfModulesOfCommRing.unit c.U.presheaf).Derivation (c.φ ≫ pr ≫ fY).c),
          (∀ j l, (dz j).d (X := op ⊤) (z l) = if j = l then (1 : Γ(c.U, ⊤)) else 0) →
          (∀ j q, (dz j).d (X := op ⊤) (χ q) = 0) →
          (∀ i q, (dℓ i).d (X := op ⊤) (χ q) =
            const (b i (QuotientAddGroup.mk (Algebra.GrothendieckAddGroup.of q))) * χ q) →
          (∀ i j, (dℓ i).d (X := op ⊤) (z j) = 0) →
          ∃ e : ι → Γ(c.U, ⊤), ∀ (V : c.U.Opens) (s : Γ(c.U, V)),
            EU.d (X := op V) s =
              ∑ j, c.U.presheaf.map (homOfLE le_top : V ⟶ ⊤).op (EU.d (X := op ⊤) (z j)) •
                  (dz j).d (X := op V) s +
                ∑ i, c.U.presheaf.map (homOfLE le_top : V ⟶ ⊤).op (e i) •
                  (dℓ i).d (X := op V) s := by
  intro P pr t
  obtain ⟨E, hker, hDt, hlog⟩ := EulerAux.exists_eulerDerivation_log sB fY
  have hrad : IsLogDerivation (DY.comap pr).radical E :=
    EulerAux.isLogDerivation_radical _ E (hlog DY)
      (fun V => EulerAux.nonempty_ratAlgebra (pr ≫ fY ≫ sB) V)
  haveI : Smooth pr := EulerAux.smooth_snd (fY ≫ sB)
  have hwt : ∀ (K : Y.IdealSheafData) {d : ℕ}, 0 < d → ∀ e : ℤ,
      IsLogDerivation (weightedSectionIdeal (K.comap pr) d e) E := fun K d hd e => by
    rw [weightedSectionIdeal_comap_of_smooth pr K hd e]
    exact hlog _
  refine ⟨E, hker, hDt, hrad, hlog, hwt, ?_⟩
  intro w c EU hEU χ z const G
  refine ⟨fun I => Etale.derivation_d_mem_ideal_comap c.φ (pr ≫ fY) E (I.comap pr) (hlog I) EU hEU,
    fun K d hd e => Etale.derivation_d_mem_ideal_comap c.φ (pr ≫ fY) E _ (hwt K hd e) EU hEU, ?_⟩
  intro ι _ b dz dℓ h1 h2 h3 h4
  haveI := c.etale_φ
  obtain ⟨R, hR1, hR2⟩ := EulerAux.exists_restrict_app (⊤ : P.Opens) (pr ≫ fY) E
  have hlogR : IsLogDerivation ((DY.comap pr).radical.comap (⊤ : P.Opens).ι) R :=
    Etale.derivation_d_mem_ideal_comap (⊤ : P.Opens).ι (pr ≫ fY) E _ hrad R hR1
  obtain ⟨-, huniq, dz', dℓ', h1', h2', h3', h4', -, -, hgen⟩ :=
    ToroidalChartOverBase.exists_basis_pullback_logDerivations c
  obtain ⟨hgen1, -⟩ := hgen b
  obtain ⟨a, e, ha⟩ := hgen1 ⊤ R hlogR
  have hdz : ∀ j, dz' j = dz j := fun j =>
    huniq _ _ (fun l => (h1' j l).trans (h1 j l).symm) (fun q => (h2' j q).trans (h2 j q).symm)
  have hdℓ : ∀ i, dℓ' (b i) = dℓ i := fun i =>
    huniq _ _ (fun j => (h4' _ j).trans (h4 i j).symm) (fun q => (h3' (b i) q).trans (h3 i q).symm)
  have hΩ : ∀ (V' : (⊤ : P.Opens).toScheme.Opens) (s : Γ(P, (⊤ : P.Opens).ι ''ᵁ V')),
      c.φ.app _ (E.d (X := op ((⊤ : P.Opens).ι ''ᵁ V')) s) =
        ∑ j, c.U.presheaf.map (homOfLE (c.φ.preimage_mono ((⊤ : P.Opens).ι_image_le V'))).op
              (a j) • (dz j).d (X := op (c.φ ⁻¹ᵁ ((⊤ : P.Opens).ι ''ᵁ V'))) (c.φ.app _ s) +
          ∑ i, c.U.presheaf.map (homOfLE (c.φ.preimage_mono ((⊤ : P.Opens).ι_image_le V'))).op
              (e i) • (dℓ i).d (X := op (c.φ ⁻¹ᵁ ((⊤ : P.Opens).ι ''ᵁ V'))) (c.φ.app _ s) := by
    intro V' s
    have := ha V' s
    rw [hR2] at this
    have e : ∀ y, ((⊤ : P.Opens).ι.appIso V').inv (((⊤ : P.Opens).ι.appIso V').hom y) = y :=
      fun y => Iso.hom_inv_id_apply _ _
    rw [e] at this
    erw [e] at this
    simpa only [hdz, hdℓ] using this
  have hle : (⊤ : c.U.Opens) ≤ c.φ ⁻¹ᵁ (⊤ : P.Opens) := fun _ _ => trivial
  let ca : Fin c.m → Γ(c.U, ⊤) := fun j => c.U.presheaf.map (homOfLE hle).op (a j)
  let ce : ι → Γ(c.U, ⊤) := fun i => c.U.presheaf.map (homOfLE hle).op (e i)
  have hgen' := EulerAux.coeff_decomposition_of_top E c.φ a e dz dℓ hle ca ce
    (fun _ => rfl) (fun _ => rfl) hΩ
  have hEq := EulerAux.eq_lincomb_of_extends E c.φ EU hEU (Sum.elim ca ce) (Sum.elim dz dℓ) hgen'
  have hz : ∀ j, EU.d (X := op ⊤) (z j) = ca j := by
    intro j
    rw [hEq]
    exact EulerAux.lincomb_top_eval (c.φ ≫ pr ≫ fY) ca ce dz dℓ z h1 h4 j
  refine ⟨ce, fun V s => ?_⟩
  simp only [hz]
  conv_lhs => rw [hEq]
  rw [EulerAux.lincomb_d, Fintype.sum_sum_type]
  simp only [Sum.elim_inl, Sum.elim_inr]

end MMP
