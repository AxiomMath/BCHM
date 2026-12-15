module
public import Mathlib
public import MMP.Attr
public import MMP.Analysis.Convex.RationalCone.ExposedFace
public import MMP.AlgebraicGeometry.Toric.OrbitIdeal
public import MMP.AlgebraicGeometry.Toroidal.Chart.Defs
public import MMP.AlgebraicGeometry.Toroidal.ChartNormalForm
public import MMP.AlgebraicGeometry.Toric.FaceOpen
public import MMP.AlgebraicGeometry.Toric.Boundary.FacePreimage
public import MMP.AlgebraicGeometry.Toric.PointClosedOrbit
public import MMP.AlgebraicGeometry.Toric.Smooth.PolynomialLocalization
public import MMP.AlgebraicGeometry.Morphisms.ClosedPointsFiniteTypeField

/-!
# Re-centring a toroidal chart

Let `(B, D_B)` be an snc pair, `f : X → B` a morphism from a normal variety, and let a toroidal
chart of `f` with respect to `(D_X, D_B)` be given, with snc chart `(q : V → B, b', z, i)` with
`k` coordinates, lattice `N`, cone `σ`, homomorphism `φ : N → ℤ^k` and étale data
`p : W → X ×_B V`, `c : W → X_σ ×_{𝔸^k} V`. For a closed point `w ∈ W` there are a face `F` of
`σ` and a set `J ⊆ {1, …, k}` of coordinates with `⟨e_j^*, φ_ℝ(F)⟩ = 0` for `j ∉ J`, and a
toroidal chart of `f` at `pr_X(p(w))` whose lattice is
`N₁ = {n ∈ N : ⟨e_j^*, φ(n)⟩ = 0 for all j ∉ J}`, whose cone is `F ⊆ (N₁)_ℝ`, whose homomorphism
is `n ↦ (⟨e_j^*, φ(n)⟩)_{j ∈ J} : N₁ → ℤ^J` and whose labelling is `i|_J`.

The face `F` is the face of the point `pr_{X_σ}(c(w))` of `X_σ`, and `J` is the set of
coordinates `z_j` vanishing at `pr_V(c(w))`; the coordinates outside `J` are units near this
point, and splitting them off from the toric model gives the new chart.

## Main results

* `ToroidalChart.exists_recenter`: a toroidal chart of `f` re-centred at the image in `X` of a
  closed point of its étale neighbourhood, with lattice `N₁`, cone `F` and coordinates `J`.

## Implementation notes

* A toroidal chart is data (`ToroidalChart`) whose lattice is a type of its own, so the
  identification of the lattice of the new chart `c'` with `N₁` is an injective homomorphism
  `ι : c'.N →ₗ[ℤ] c.N` with range `N₁`. The cone of `c'` is `F` in the sense that its image under
  `ι_ℝ` is `F`. The coordinates of `c'` are identified with `J` by an equivalence
  `κ : Fin c'.n ≃ J`, so that `c'.φ m l = c.φ (ι m) (κ l)`, and the labelling of `c'` is `i|_J`
  in the sense that `c'.i l` and `c.i (κ l)` are the same prime divisor of `B` (their membership
  proofs refer to different base points).
* The pairing `⟨e_j^*, φ_ℝ(u)⟩` is written, as in `ToroidalChart`, with `pairingBaseChange` of
  the evaluation pairing of `Module.Dual ℤ (Fin k → ℤ)`, and faces are
  `PointedCone.IsExposedFaceOf` for the evaluation pairing of `Module.Dual ℤ N`.
* The base field is an algebraically closed field of characteristic zero in place of `ℂ`.
* `D_X` is not assumed reduced: the boundary condition of a toroidal chart only involves the
  support of `D_X`.

## References

* [D. Abramovich, K. Karu, *Weak semistable reduction in characteristic 0*]
-/

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry TensorProduct

universe u

namespace MMP

open MMP.Mori

namespace Recenter

section Toric

variable (k : Type u) [Field k] {N : Type} [AddCommGroup N]

/-- The dual monoid `P_σ`. -/
private noncomputable abbrev PM (σ : Set (ℝ ⊗[ℤ] N)) : AddSubmonoid (Module.Dual ℤ N) :=
  toricMonoid ℝ (LinearMap.id : Module.Dual ℤ N →ₗ[ℤ] Module.Dual ℤ N) σ

/-- The affine toric variety. -/
private noncomputable abbrev TV (σ : Set (ℝ ⊗[ℤ] N)) : Scheme.{u} :=
  affineToricVariety k ℝ (LinearMap.id : Module.Dual ℤ N →ₗ[ℤ] Module.Dual ℤ N) σ

variable {k}

private lemma single_mem_supp {σ : Set (ℝ ⊗[ℤ] N)} {m : Module.Dual ℤ N} (hm : m ∈ PM σ) :
    AddMonoidAlgebra.of' k (Module.Dual ℤ N) m ∈ supportedSubalgebra k (PM σ) := by
  classical
  rw [Submodule.mem_toSubalgebra, AddMonoidAlgebra.mem_supported]
  exact (Finset.coe_subset.2 Finsupp.support_single_subset).trans
    (by rw [Finset.coe_singleton]; exact Set.singleton_subset_iff.2 hm)

/-- The character `χ^m`. -/
private noncomputable def chi (k : Type u) [Field k] {σ : Set (ℝ ⊗[ℤ] N)} (m : Module.Dual ℤ N)
    (hm : m ∈ PM σ) : supportedSubalgebra k (PM σ) :=
  ⟨AddMonoidAlgebra.of' k (Module.Dual ℤ N) m, single_mem_supp hm⟩

/-- The function `χ^m` pulled back along `g`. -/
private noncomputable def ev {k : Type u} [Field k] {S : Scheme.{u}} {σ : Set (ℝ ⊗[ℤ] N)}
    (g : S ⟶ TV k σ) (m : Module.Dual ℤ N) (hm : m ∈ PM σ) : Γ(S, ⊤) :=
  g.appTop ((Scheme.ΓSpecIso (.of (supportedSubalgebra k (PM σ)))).inv (chi k m hm))

private lemma ev_comp {k : Type u} [Field k] {S S' : Scheme.{u}} {σ : Set (ℝ ⊗[ℤ] N)}
    (h : S' ⟶ S) (g : S ⟶ TV k σ) (m : Module.Dual ℤ N) (hm : m ∈ PM σ) :
    ev (h ≫ g) m hm = h.appTop (ev g m hm) := by
  unfold ev
  rw [Scheme.Hom.comp_appTop]
  rfl

private lemma ev_congr {S : Scheme.{u}} {σ : Set (ℝ ⊗[ℤ] N)} (g : S ⟶ TV k σ)
    {m m' : Module.Dual ℤ N} (h : m = m') (hm : m ∈ PM σ) (hm' : m' ∈ PM σ) :
    ev g m hm = ev g m' hm' := by
  subst h; rfl

private lemma appTop_specMap_inv' {R S : CommRingCat.{u}} (f : R ⟶ S) (x : R) :
    (Spec.map f).appTop ((Scheme.ΓSpecIso R).inv x) = (Scheme.ΓSpecIso S).inv (f x) := by
  have := Scheme.ΓSpecIso_inv_naturality f
  exact (congrArg (fun F => F.hom x) this).symm

private lemma dualMap_mem_PM {N' : Type} [AddCommGroup N'] (φ : N →ₗ[ℤ] N')
    {σ : Set (ℝ ⊗[ℤ] N)} {σ' : Set (ℝ ⊗[ℤ] N')} (h : Set.MapsTo (φ.baseChange ℝ) σ σ')
    {m' : Module.Dual ℤ N'} (hm' : m' ∈ PM σ') : φ.dualMap m' ∈ PM σ := by
  intro u hu
  change 0 ≤ pairingBaseChange ℝ (LinearMap.id : Module.Dual ℤ N →ₗ[ℤ] Module.Dual ℤ N).flip u
    (1 ⊗ₜ φ.dualMap m')
  have key : ∀ u : ℝ ⊗[ℤ] N, pairingBaseChange ℝ
      (LinearMap.id : Module.Dual ℤ N →ₗ[ℤ] Module.Dual ℤ N).flip u (1 ⊗ₜ φ.dualMap m') =
      pairingBaseChange ℝ (LinearMap.id : Module.Dual ℤ N' →ₗ[ℤ] Module.Dual ℤ N').flip
        (φ.baseChange ℝ u) (1 ⊗ₜ m') := by
    intro u
    induction u using TensorProduct.induction_on with
    | zero => simp
    | tmul a n => simp
    | add x y hx hy => simp only [map_add, LinearMap.add_apply, hx, hy]
  rw [key]
  exact hm' (h hu)

private lemma ev_toricMorphism {N' : Type} [AddCommGroup N'] (φ : N →ₗ[ℤ] N')
    {σ : Set (ℝ ⊗[ℤ] N)} {σ' : Set (ℝ ⊗[ℤ] N')} (h : Set.MapsTo (φ.baseChange ℝ) σ σ')
    {S : Scheme.{u}} (g : S ⟶ TV k σ) (m' : Module.Dual ℤ N') (hm' : m' ∈ PM σ') :
    ev (g ≫ toricMorphism k ℝ (p := LinearMap.id) (p' := LinearMap.id) φ φ.dualMap
      (fun _ _ => rfl) h) m' hm' = ev g (φ.dualMap m') (dualMap_mem_PM φ h hm') := by
  rw [ev_comp]
  unfold ev
  congr 1
  unfold toricMorphism
  rw [appTop_specMap_inv']
  congr 1
  apply Subtype.ext
  simp [chi, AddMonoidAlgebra.of'_apply]

/-- The structure morphism `X_σ ⟶ Spec k`. -/
private noncomputable abbrev strT (k : Type u) [Field k] (σ : Set (ℝ ⊗[ℤ] N)) :
    TV k σ ⟶ Spec (.of k) :=
  Spec.map (CommRingCat.ofHom (algebraMap k (supportedSubalgebra k (PM σ))))

private lemma toricMorphism_str {N' : Type} [AddCommGroup N'] (k : Type u) [Field k]
    (φ : N →ₗ[ℤ] N') {σ : Set (ℝ ⊗[ℤ] N)} {σ' : Set (ℝ ⊗[ℤ] N')}
    (h : Set.MapsTo (φ.baseChange ℝ) σ σ') :
    toricMorphism k ℝ (p := LinearMap.id) (p' := LinearMap.id) φ φ.dualMap (fun _ _ => rfl) h ≫
      strT k σ' = strT k σ := by
  have : ∃ g : supportedSubalgebra k (PM σ') →ₐ[k] supportedSubalgebra k (PM σ),
      toricMorphism k ℝ (p := LinearMap.id) (p' := LinearMap.id) φ φ.dualMap (fun _ _ => rfl) h =
        Spec.map (CommRingCat.ofHom g.toRingHom) := ⟨_, rfl⟩
  obtain ⟨g, hg⟩ := this
  rw [hg]
  unfold strT
  rw [← Spec.map_comp]
  congr 1
  refine CommRingCat.hom_ext (RingHom.ext fun a => ?_)
  exact g.commutes a

end Toric

section Tau

variable {n : ℕ} (u : Module.Basis (Fin n) ℤ (Fin n → ℤ)) (r : ℕ)

/-- The cone `τ'` as a set. -/
private noncomputable abbrev tauSet : Set (ℝ ⊗[ℤ] (Fin n → ℤ)) :=
  (_root_.PointedCone.hull ℝ ((fun l => (1 : ℝ) ⊗ₜ[ℤ] u l) '' {l : Fin n | (l : ℕ) < r}) : Set _)

private lemma dualBasis_mem_PM_hull (S : Set (Fin n)) (l : Fin n) :
    u.dualBasis l ∈ PM ((_root_.PointedCone.hull ℝ ((fun l => (1 : ℝ) ⊗ₜ[ℤ] u l) '' S) :
      _root_.PointedCone ℝ (ℝ ⊗[ℤ] (Fin n → ℤ))) : Set (ℝ ⊗[ℤ] (Fin n → ℤ))) := by
  classical
  show (1 : ℝ) ⊗ₜ _ ∈ _root_.PointedCone.dual _ _
  rw [_root_.PointedCone.dual_hull, _root_.PointedCone.mem_dual]
  simp [Module.Basis.dualBasis_apply_self, Finsupp.single_apply]
  intro j _
  split_ifs <;> simp

private lemma dualBasis_mem_PM (l : Fin n) : u.dualBasis l ∈ PM (tauSet u r) :=
  dualBasis_mem_PM_hull u {l : Fin n | (l : ℕ) < r} l

/-- The coordinate vector `χ^{u_j^*}` of `X_{τ'}`. -/
private noncomputable def tauCoord (k : Type u) [Field k] (j : Fin n) :
    Γ(TV k (tauSet u r), ⊤) :=
  (Scheme.ΓSpecIso (.of (supportedSubalgebra k (PM (tauSet u r))))).inv
    (chi k (u.dualBasis j) (dualBasis_mem_PM u r j))

private theorem isLocalization_of_set (k : Type u) [Field k] (σ : Set (ℝ ⊗[ℤ] (Fin n → ℤ)))
    (hmem : ∀ i, u.dualBasis i ∈ PM σ)
    (hσ : σ = ((_root_.PointedCone.hull ℝ ((fun i : ULift.{u} (Fin n) =>
      (1 : ℝ) ⊗ₜ[ℤ] (u.reindex Equiv.ulift.symm) i) ''
      ↑(Finset.univ.filter fun j : ULift.{u} (Fin n) => (j.down : ℕ) < r)) :
      _root_.PointedCone ℝ (ℝ ⊗[ℤ] (Fin n → ℤ))) : Set (ℝ ⊗[ℤ] (Fin n → ℤ))))
    (inst : Algebra (MvPolynomial (ULift.{u} (Fin n)) k) (supportedSubalgebra k (PM σ)))
    (hinst : ∀ x, algebraMap (MvPolynomial (ULift.{u} (Fin n)) k) (supportedSubalgebra k (PM σ)) x =
      (MvPolynomial.aeval (R := k) fun j : ULift.{u} (Fin n) =>
        (chi k (u.dualBasis j.down) (hmem j.down) :
          supportedSubalgebra k (PM σ))) x) :
    IsLocalization.Away (∏ j ∈ (Finset.univ.filter fun j : ULift.{u} (Fin n) => (j.down : ℕ) < r)ᶜ,
      (MvPolynomial.X j : MvPolynomial (ULift.{u} (Fin n)) k))
      (supportedSubalgebra k (PM σ)) := by
  classical
  subst hσ
  have key := isLocalization_away_prod_X_toricMonoid_hull_basis (k := k) (𝕜 := ℝ)
    (u.reindex (Equiv.ulift.symm : Fin n ≃ ULift.{u} (Fin n)))
    (Finset.univ.filter fun j : ULift.{u} (Fin n) => (j.down : ℕ) < r)
  have hdb : ∀ i : ULift.{u} (Fin n),
      (u.reindex (Equiv.ulift.symm : Fin n ≃ ULift.{u} (Fin n))).dualBasis i =
        u.dualBasis i.down := by
    intro i; ext x; simp [Module.Basis.dualBasis_apply]
  let keyInst : Algebra (MvPolynomial (ULift.{u} (Fin n)) k) (supportedSubalgebra k (PM
      ((_root_.PointedCone.hull ℝ ((fun i : ULift.{u} (Fin n) =>
      (1 : ℝ) ⊗ₜ[ℤ] (u.reindex Equiv.ulift.symm) i) ''
      ↑(Finset.univ.filter fun j : ULift.{u} (Fin n) => (j.down : ℕ) < r)) :
      _root_.PointedCone ℝ (ℝ ⊗[ℤ] (Fin n → ℤ))) : Set (ℝ ⊗[ℤ] (Fin n → ℤ))))) :=
    (MvPolynomial.aeval (R := k) fun i => (⟨AddMonoidAlgebra.of' k (Module.Dual ℤ (Fin n → ℤ))
      ((u.reindex (Equiv.ulift.symm : Fin n ≃ ULift.{u} (Fin n))).dualBasis i), by
        classical
        rw [Submodule.mem_toSubalgebra, AddMonoidAlgebra.mem_supported]
        intro m hm
        obtain ⟨rfl, -⟩ : m = (u.reindex (Equiv.ulift.symm : Fin n ≃ ULift.{u} (Fin n))).dualBasis i ∧
          ¬(0 : k) = 1 := by
          simpa [AddMonoidAlgebra.of'_apply, Finsupp.single_apply, eq_comm] using hm
        show (1 : ℝ) ⊗ₜ _ ∈ _root_.PointedCone.dual _ _
        rw [_root_.PointedCone.dual_hull, _root_.PointedCone.mem_dual]
        simp [Module.Basis.dualBasis_apply_self, Finsupp.single_apply]
        intro j _
        split_ifs <;> simp⟩ : _)).toRingHom.toAlgebra
  have key' : @IsLocalization.Away _ _ (∏ j ∈ (Finset.univ.filter fun j : ULift.{u} (Fin n) =>
      (j.down : ℕ) < r)ᶜ, (MvPolynomial.X j : MvPolynomial (ULift.{u} (Fin n)) k)) _ _ keyInst := key
  have : inst = keyInst := by
    refine Algebra.algebra_ext _ _ (fun x => ?_)
    rw [hinst]
    show _ = (MvPolynomial.aeval _) x
    congr 2
    funext j
    apply Subtype.ext
    simp [chi, hdb]
  rw [this]
  exact key'

private theorem tauSet_eq_hull :
    tauSet u r = ((_root_.PointedCone.hull ℝ ((fun i : ULift.{u} (Fin n) =>
      (1 : ℝ) ⊗ₜ[ℤ] (u.reindex Equiv.ulift.symm) i) ''
      ↑(Finset.univ.filter fun j : ULift.{u} (Fin n) => (j.down : ℕ) < r)) :
      _root_.PointedCone ℝ (ℝ ⊗[ℤ] (Fin n → ℤ))) : Set (ℝ ⊗[ℤ] (Fin n → ℤ))) := by
  classical
  unfold tauSet
  congr 3
  ext v
  simp only [Set.mem_image, Finset.coe_filter, Finset.mem_univ, true_and, Set.mem_setOf_eq]
  constructor
  · rintro ⟨l, hl, rfl⟩
    exact ⟨⟨l⟩, hl, by simp⟩
  · rintro ⟨i, hi, rfl⟩
    exact ⟨i.down, hi, by simp⟩

/-- The ring map `k[x_j] → k[P_{τ'}]`, `x_j ↦ χ^{u_j^*}`. -/
private noncomputable def thetaTau (k : Type u) [Field k] :
    MvPolynomial (ULift.{u} (Fin n)) k →+* supportedSubalgebra k (PM (tauSet u r)) :=
  (MvPolynomial.aeval (R := k) fun j : ULift.{u} (Fin n) =>
    (chi k (u.dualBasis j.down) (dualBasis_mem_PM u r j.down) :
      supportedSubalgebra k (PM (tauSet u r)))).toRingHom

/-- The open immersion `X_{τ'} ⟶ 𝔸^n`. -/
private noncomputable def PsiTau (k : Type u) [Field k] :
    TV k (tauSet u r) ⟶ 𝔸(ULift.{u} (Fin n); Spec (.of k)) :=
  AffineSpace.homOfVector (strT k (tauSet u r)) (fun j => tauCoord u r k j.down)

private theorem PsiTau_eq (k : Type u) [Field k] :
    PsiTau u r k = Spec.map (CommRingCat.ofHom (thetaTau u r k)) ≫
      (AffineSpace.SpecIso (ULift.{u} (Fin n)) (.of k)).inv := by
  apply AffineSpace.hom_ext
  · rw [PsiTau, AffineSpace.homOfVector_over, Category.assoc, AffineSpace.SpecIso_inv_over,
      ← Spec.map_comp]
    refine congrArg Spec.map (CommRingCat.hom_ext (RingHom.ext fun a => ?_))
    simp [thetaTau]
  · intro j
    rw [PsiTau, AffineSpace.homOfVector_appTop_coord, Scheme.Hom.comp_appTop,
      CommRingCat.comp_apply, AffineSpace.SpecIso_inv_appTop_coord, appTop_specMap_inv']
    simp [thetaTau, tauCoord]

private theorem isOpenImmersion_PsiTau (k : Type u) [Field k] : IsOpenImmersion (PsiTau u r k) := by
  classical
  rw [PsiTau_eq]
  letI : Algebra (MvPolynomial (ULift.{u} (Fin n)) k) (supportedSubalgebra k (PM (tauSet u r))) :=
    (thetaTau u r k).toAlgebra
  haveI := isLocalization_of_set u r k (tauSet u r) (dualBasis_mem_PM u r) (tauSet_eq_hull u r)
    inferInstance (fun x => rfl)
  haveI := IsOpenImmersion.of_isLocalization (S := supportedSubalgebra k (PM (tauSet u r)))
    (∏ j ∈ (Finset.univ.filter fun j : ULift.{u} (Fin n) => (j.down : ℕ) < r)ᶜ,
      (MvPolynomial.X j : MvPolynomial (ULift.{u} (Fin n)) k))
  infer_instance

private lemma appTop_toSpecΓ_specMap_inv {A : CommRingCat.{u}} {S : Scheme.{u}}
    (f : A ⟶ Γ(S, ⊤)) (x : A) :
    (S.toSpecΓ ≫ Spec.map f).appTop ((Scheme.ΓSpecIso A).inv x) = f x := by
  rw [Scheme.Hom.comp_appTop]
  show S.toSpecΓ.appTop ((Spec.map f).appTop ((Scheme.ΓSpecIso A).inv x)) = _
  rw [appTop_specMap_inv', Scheme.toSpecΓ_appTop]
  simp

/-- The structure ring map `k → Γ(S, ⊤)`. -/
private noncomputable def ringOfStr {k : Type u} [Field k] {S : Scheme.{u}}
    (s : S ⟶ Spec (.of k)) : k →+* Γ(S, ⊤) :=
  ((Scheme.ΓSpecIso (.of k)).inv ≫ s.appTop).hom

/-- A morphism `S ⟶ X_{τ'}` with prescribed coordinates `a_l`, which are units for `l ≥ r`. -/
private theorem exists_hom_tau {k : Type u} [Field k] {S : Scheme.{u}}
    (sS : S ⟶ Spec (.of k)) (a : Fin n → Γ(S, ⊤)) (ha : ∀ l : Fin n, r ≤ (l : ℕ) → IsUnit (a l)) :
    ∃ y : S ⟶ TV k (tauSet u r), y ≫ strT k (tauSet u r) = sS ∧
      y ≫ PsiTau u r k = AffineSpace.homOfVector sS (fun j : ULift.{u} (Fin n) => a j.down) ∧
      ∀ l, y.appTop (tauCoord u r k l) = a l := by
  classical
  letI : Algebra k Γ(S, ⊤) := (ringOfStr sS).toAlgebra
  let θ' : MvPolynomial (ULift.{u} (Fin n)) k →ₐ[k] Γ(S, ⊤) :=
    MvPolynomial.aeval (fun j : ULift.{u} (Fin n) => a j.down)
  letI : Algebra (MvPolynomial (ULift.{u} (Fin n)) k) (supportedSubalgebra k (PM (tauSet u r))) :=
    (thetaTau u r k).toAlgebra
  haveI := isLocalization_of_set u r k (tauSet u r) (dualBasis_mem_PM u r) (tauSet_eq_hull u r)
    inferInstance (fun x => rfl)
  have hunit : IsUnit (θ'.toRingHom (∏ j ∈ (Finset.univ.filter fun j : ULift.{u} (Fin n) =>
      (j.down : ℕ) < r)ᶜ, (MvPolynomial.X j : MvPolynomial (ULift.{u} (Fin n)) k))) := by
    rw [map_prod]
    refine IsUnit.prod_iff.2 fun j hj => ?_
    have : r ≤ (j.down : ℕ) := by
      simpa using hj
    simpa [θ'] using ha j.down this
  let f : supportedSubalgebra k (PM (tauSet u r)) →+* Γ(S, ⊤) :=
    IsLocalization.Away.lift (∏ j ∈ (Finset.univ.filter fun j : ULift.{u} (Fin n) =>
      (j.down : ℕ) < r)ᶜ, (MvPolynomial.X j : MvPolynomial (ULift.{u} (Fin n)) k))
      hunit
  have hf : ∀ x, f (algebraMap (MvPolynomial (ULift.{u} (Fin n)) k)
      (supportedSubalgebra k (PM (tauSet u r))) x) = θ' x := fun x =>
    IsLocalization.lift_eq _ x
  have hfk : ∀ c : k, f (algebraMap k (supportedSubalgebra k (PM (tauSet u r))) c) =
      ringOfStr sS c := by
    intro c
    have h1 : algebraMap k (supportedSubalgebra k (PM (tauSet u r))) c =
        algebraMap (MvPolynomial (ULift.{u} (Fin n)) k)
          (supportedSubalgebra k (PM (tauSet u r))) (MvPolynomial.C c) := by
      show _ = thetaTau u r k (MvPolynomial.C c)
      simp [thetaTau]
    rw [h1, hf]
    exact MvPolynomial.aeval_C _ c
  let y : S ⟶ TV k (tauSet u r) := S.toSpecΓ ≫ Spec.map (CommRingCat.ofHom f)
  have hcoord : ∀ l, y.appTop (tauCoord u r k l) = a l := by
    intro l
    unfold tauCoord
    rw [show y = S.toSpecΓ ≫ Spec.map (CommRingCat.ofHom f) from rfl,
      appTop_toSpecΓ_specMap_inv]
    have : chi k (u.dualBasis l) (dualBasis_mem_PM u r l) =
        algebraMap (MvPolynomial (ULift.{u} (Fin n)) k)
          (supportedSubalgebra k (PM (tauSet u r))) (MvPolynomial.X ⟨l⟩) := by
      show _ = thetaTau u r k (MvPolynomial.X ⟨l⟩)
      simp [thetaTau]
    show f _ = _
    rw [this, hf]
    simp [θ']
  have hstr : y ≫ strT k (tauSet u r) = sS := by
    apply ext_of_isAffine
    refine CommRingCat.hom_ext (RingHom.ext fun x => ?_)
    obtain ⟨c, rfl⟩ : ∃ c : k, (Scheme.ΓSpecIso (.of k)).inv c = x :=
      ⟨(Scheme.ΓSpecIso (.of k)).hom x, by simp⟩
    rw [Scheme.Hom.comp_appTop]
    show (S.toSpecΓ ≫ Spec.map (CommRingCat.ofHom f)).appTop
      ((strT k (tauSet u r)).appTop ((Scheme.ΓSpecIso (.of k)).inv c)) =
        sS.appTop ((Scheme.ΓSpecIso (.of k)).inv c)
    rw [strT, appTop_specMap_inv', appTop_toSpecΓ_specMap_inv]
    exact hfk c
  refine ⟨y, hstr, ?_, hcoord⟩
  apply AffineSpace.hom_ext
  · rw [Category.assoc, PsiTau, AffineSpace.homOfVector_over, AffineSpace.homOfVector_over, hstr]
  · intro j
    rw [AffineSpace.homOfVector_appTop_coord, Scheme.Hom.comp_appTop, CommRingCat.comp_apply,
      PsiTau, AffineSpace.homOfVector_appTop_coord]
    exact hcoord j.down

end Tau

section Perm

variable {n : ℕ}

private def liftEquiv (π : Fin n ≃ Fin n) : ULift.{u} (Fin n) ≃ ULift.{u} (Fin n) :=
  (Equiv.ulift.trans π).trans Equiv.ulift.symm

private lemma liftEquiv_down (π : Fin n ≃ Fin n) (l : ULift.{u} (Fin n)) :
    (liftEquiv π l).down = π l.down := rfl

/-- The coordinate permutation `𝔸^n ⟶ 𝔸^n`, `l ↦ x_{π l}`. -/
private noncomputable abbrev Eperm (S : Scheme.{u}) (π : Fin n ≃ Fin n) :
    𝔸(ULift.{u} (Fin n); S) ⟶ 𝔸(ULift.{u} (Fin n); S) :=
  AffineSpace.reindex (fun l => liftEquiv π l) S

private theorem Eperm_comp (S : Scheme.{u}) (π ρ : Fin n ≃ Fin n) :
    Eperm S π ≫ Eperm S ρ = Eperm S (ρ.trans π) := by
  apply AffineSpace.hom_ext
  · rw [Category.assoc]
    simp [AffineSpace.reindex_over]
  · intro j
    rw [Scheme.Hom.comp_appTop, CommRingCat.comp_apply, AffineSpace.reindex_appTop_coord,
      AffineSpace.reindex_appTop_coord, AffineSpace.reindex_appTop_coord]
    rfl

private theorem Eperm_refl (S : Scheme.{u}) : Eperm S (Equiv.refl (Fin n)) = 𝟙 _ := by
  exact AffineSpace.reindex_id S

private theorem isIso_Eperm (S : Scheme.{u}) (π : Fin n ≃ Fin n) : IsIso (Eperm S π) := by
  refine ⟨Eperm S π.symm, ?_, ?_⟩
  · rw [Eperm_comp]
    have : π.symm.trans π = Equiv.refl _ := by ext; simp
    rw [this, Eperm_refl]
  · rw [Eperm_comp]
    have : π.trans π.symm = Equiv.refl _ := by ext; simp
    rw [this, Eperm_refl]

end Perm

/-- The orthant `ℝ^n_{≥0}`. -/
private abbrev orthant (n : ℕ) : Set (ℝ ⊗[ℤ] (Fin n → ℤ)) :=
  {v | ∀ j : Fin n, 0 ≤ pairingBaseChange ℝ
    (LinearMap.id : Module.Dual ℤ (Fin n → ℤ) →ₗ[ℤ] Module.Dual ℤ (Fin n → ℤ)).flip v
    (1 ⊗ₜ LinearMap.proj j)}

private lemma proj_mem_PM_orthant {n : ℕ} (j : Fin n) :
    (LinearMap.proj j : Module.Dual ℤ (Fin n → ℤ)) ∈ PM (orthant n) := fun _ hv => hv j

/-- The toric morphism `X_σ ⟶ 𝔸^n` of a toroidal chart. -/
private noncomputable abbrev Gtor {k : Type u} [Field k] {N : Type} [AddCommGroup N] {n : ℕ}
    {σ : Set (ℝ ⊗[ℤ] N)} (φ : N →ₗ[ℤ] (Fin n → ℤ))
    (h : Set.MapsTo (φ.baseChange ℝ) σ (orthant n)) :
    TV k σ ⟶ 𝔸(ULift.{u} (Fin n); Spec (.of k)) :=
  toricMorphism k ℝ (p := LinearMap.id) (p' := LinearMap.id) φ φ.dualMap (fun _ _ => rfl) h ≫
    AffineSpace.homOfVector
      (Spec.map (CommRingCat.ofHom (algebraMap k _)))
      (fun j : ULift.{u} (Fin n) =>
        (Scheme.ΓSpecIso _).inv ⟨AddMonoidAlgebra.single (LinearMap.proj j.down) 1, by
          classical
          rw [Submodule.mem_toSubalgebra, AddMonoidAlgebra.mem_supported]
          rw [AddMonoidAlgebra.coeff_single]
          refine (Finset.coe_subset.2 Finsupp.support_single_subset).trans ?_
          simp only [Finset.coe_singleton, Set.singleton_subset_iff]
          exact fun _ hu => hu j.down⟩)

private lemma coord_Gtor {k : Type u} [Field k] {N : Type} [AddCommGroup N] {n : ℕ}
    {σ : Set (ℝ ⊗[ℤ] N)} (φ : N →ₗ[ℤ] (Fin n → ℤ))
    (h : Set.MapsTo (φ.baseChange ℝ) σ (orthant n)) {S : Scheme.{u}} (g : S ⟶ TV k σ) (j : Fin n) :
    (g ≫ Gtor (k := k) φ h).appTop (AffineSpace.coord (Spec (.of k)) (ULift.up j)) =
      ev g (φ.dualMap (LinearMap.proj j))
        (dualMap_mem_PM φ h (proj_mem_PM_orthant j)) := by
  rw [← ev_toricMorphism φ h g (LinearMap.proj j) (proj_mem_PM_orthant j)]
  have e : g ≫ Gtor (k := k) φ h = (g ≫ toricMorphism k ℝ (p := LinearMap.id) (p' := LinearMap.id) φ
      φ.dualMap (fun _ _ => rfl) h) ≫
      AffineSpace.homOfVector (Spec.map (CommRingCat.ofHom (algebraMap k _)))
      (fun j : ULift.{u} (Fin n) =>
        (Scheme.ΓSpecIso _).inv ⟨AddMonoidAlgebra.single (LinearMap.proj j.down) 1, by
          classical
          rw [Submodule.mem_toSubalgebra, AddMonoidAlgebra.mem_supported]
          rw [AddMonoidAlgebra.coeff_single]
          refine (Finset.coe_subset.2 Finsupp.support_single_subset).trans ?_
          simp only [Finset.coe_singleton, Set.singleton_subset_iff]
          exact fun _ hu => hu j.down⟩) :=
    (Category.assoc _ _ _).symm
  rw [e, Scheme.Hom.comp_appTop, CommRingCat.comp_apply, AffineSpace.homOfVector_appTop_coord]
  rfl

private lemma Gtor_over {k : Type u} [Field k] {N : Type} [AddCommGroup N] {n : ℕ}
    {σ : Set (ℝ ⊗[ℤ] N)} (φ : N →ₗ[ℤ] (Fin n → ℤ))
    (h : Set.MapsTo (φ.baseChange ℝ) σ (orthant n)) :
    Gtor (k := k) φ h ≫ (𝔸(ULift.{u} (Fin n); Spec (.of k)) ↘ Spec (.of k)) = strT k σ := by
  unfold Gtor
  rw [Category.assoc, AffineSpace.homOfVector_over]
  exact toricMorphism_str k φ h

private theorem toric_Psi_Eperm {k : Type u} [Field k] {N : Type} [AddCommGroup N] {n : ℕ}
    (u : Module.Basis (Fin n) ℤ (Fin n → ℤ)) (r : ℕ) (π : Fin n ≃ Fin n)
    (hu : ∀ l, u.dualBasis l = LinearMap.proj (π l))
    {σ : Set (ℝ ⊗[ℤ] N)} (φ : N →ₗ[ℤ] (Fin n → ℤ))
    (hφτ : Set.MapsTo (φ.baseChange ℝ) σ (tauSet u r))
    (hφO : Set.MapsTo (φ.baseChange ℝ) σ (orthant n)) :
    toricMorphism k ℝ (p := LinearMap.id) (p' := LinearMap.id) φ φ.dualMap (fun _ _ => rfl) hφτ ≫
      PsiTau u r k ≫ Eperm (Spec (.of k)) π.symm = Gtor φ hφO := by
  apply AffineSpace.hom_ext
  · rw [Category.assoc, Category.assoc, AffineSpace.reindex_over, Gtor_over]
    unfold PsiTau
    rw [AffineSpace.homOfVector_over]
    exact toricMorphism_str k φ hφτ
  · intro j
    have h1 := coord_Gtor (k := k) φ hφO (𝟙 _) j.down
    rw [Category.id_comp] at h1
    have h2 : ∀ l : Fin n, (toricMorphism k ℝ (p := LinearMap.id) (p' := LinearMap.id) φ
        φ.dualMap (fun _ _ => rfl) hφτ).appTop (tauCoord u r k l) =
        ev (𝟙 (TV k σ)) (φ.dualMap (u.dualBasis l))
          (dualMap_mem_PM φ hφτ (dualBasis_mem_PM u r l)) := by
      intro l
      have := ev_toricMorphism (k := k) φ hφτ (𝟙 (TV k σ)) (u.dualBasis l)
        (dualBasis_mem_PM u r l)
      rw [Category.id_comp] at this
      exact this
    rw [Scheme.Hom.comp_appTop, CommRingCat.comp_apply, Scheme.Hom.comp_appTop,
      CommRingCat.comp_apply, AffineSpace.reindex_appTop_coord]
    have h3 : (PsiTau u r k).appTop (AffineSpace.coord (Spec (.of k))
        (liftEquiv π.symm j)) = tauCoord u r k (π.symm j.down) := by
      unfold PsiTau
      rw [AffineSpace.homOfVector_appTop_coord]
      rfl
    rw [h3, h2]
    refine Eq.trans ?_ h1.symm
    refine ev_congr _ ?_ _ _
    rw [hu, Equiv.apply_symm_apply]

private theorem smooth_of_comp_isOpenImmersion {A B C : Scheme.{u}} (y : A ⟶ B) (Ψ : B ⟶ C)
    [IsOpenImmersion Ψ] [Smooth (y ≫ Ψ)] : Smooth y := by
  have h : IsPullback y (𝟙 A) Ψ (y ≫ Ψ) :=
    IsPullback.of_vert_isIso_mono ⟨by simp⟩
  exact MorphismProperty.of_isPullback (P := @Smooth) h.flip ‹_›

/-- A smooth morphism `S ⟶ 𝔸^n` with the coordinates `z_{π l}`, `l ≥ r`, units factors through a
smooth `S ⟶ X_{τ'}`. -/
private theorem exists_smooth_hom_tau {k : Type u} [Field k] {n : ℕ}
    (u : Module.Basis (Fin n) ℤ (Fin n → ℤ)) (r : ℕ) (π : Fin n ≃ Fin n)
    {S : Scheme.{u}} (sS : S ⟶ Spec (.of k)) (zS : Fin n → Γ(S, ⊤))
    (hz : ∀ l : Fin n, r ≤ (l : ℕ) → IsUnit (zS (π l)))
    (hsm : Smooth (AffineSpace.homOfVector sS (fun j : ULift.{u} (Fin n) => zS j.down))) :
    ∃ y : S ⟶ TV k (tauSet u r), Smooth y ∧ y ≫ strT k (tauSet u r) = sS ∧
      (∀ l, y.appTop (tauCoord u r k l) = zS (π l)) ∧
      y ≫ PsiTau u r k ≫ Eperm (Spec (.of k)) π.symm =
        AffineSpace.homOfVector sS (fun j : ULift.{u} (Fin n) => zS j.down) := by
  obtain ⟨y, hystr, hyPsi, hycoord⟩ := exists_hom_tau u r sS (fun l => zS (π l)) hz
  have hE : y ≫ PsiTau u r k ≫ Eperm (Spec (.of k)) π.symm =
      AffineSpace.homOfVector sS (fun j : ULift.{u} (Fin n) => zS j.down) := by
    apply AffineSpace.hom_ext
    · rw [Category.assoc, Category.assoc, AffineSpace.reindex_over, AffineSpace.homOfVector_over,
        PsiTau, AffineSpace.homOfVector_over, hystr]
    · intro j
      rw [Scheme.Hom.comp_appTop, CommRingCat.comp_apply, Scheme.Hom.comp_appTop,
        CommRingCat.comp_apply, AffineSpace.reindex_appTop_coord]
      have h3 : (PsiTau u r k).appTop (AffineSpace.coord (Spec (.of k))
          (liftEquiv π.symm j)) = tauCoord u r k (π.symm j.down) := by
        unfold PsiTau
        rw [AffineSpace.homOfVector_appTop_coord]
        rfl
      rw [h3, hycoord, AffineSpace.homOfVector_appTop_coord]
      simp
  have hsm' : Smooth (y ≫ PsiTau u r k) := by
    have : y ≫ PsiTau u r k = AffineSpace.homOfVector sS
        (fun j : ULift.{u} (Fin n) => zS j.down) ≫ Eperm (Spec (.of k)) π := by
      rw [hyPsi]
      apply AffineSpace.hom_ext
      · rw [AffineSpace.homOfVector_over, Category.assoc, AffineSpace.reindex_over,
          AffineSpace.homOfVector_over]
      · intro j
        rw [Scheme.Hom.comp_appTop, CommRingCat.comp_apply, AffineSpace.reindex_appTop_coord,
          AffineSpace.homOfVector_appTop_coord, AffineSpace.homOfVector_appTop_coord]
        rfl
    rw [this]
    haveI := hsm
    haveI := isIso_Eperm (Spec (.of k)) π
    infer_instance
  haveI := isOpenImmersion_PsiTau u r k
  haveI := hsm'
  exact ⟨y, smooth_of_comp_isOpenImmersion y (PsiTau u r k), hystr, hycoord, hE⟩

/-- Restricting an étale morphism `c : W ⟶ X_σ ×_A V` to the preimage of the open subscheme
`X_F ×_A V₀`. -/
private theorem exists_restrict {XF Xσ A V₀ V W : Scheme.{u}} (j : XF ⟶ Xσ) (ι₀ : V₀ ⟶ V)
    [IsOpenImmersion j] [QuasiCompact j] [IsOpenImmersion ι₀] [QuasiCompact ι₀]
    (G : Xσ ⟶ A) (zh : V ⟶ A) (c : W ⟶ pullback G zh) [Etale c] (w : W) (s' : XF) (v' : V₀)
    (hs' : j.base s' = (c ≫ pullback.fst G zh).base w)
    (hv' : ι₀.base v' = (c ≫ pullback.snd G zh).base w) :
    ∃ (W' : Scheme.{u}) (ι : W' ⟶ W) (cc : W' ⟶ pullback (j ≫ G) (ι₀ ≫ zh)) (w' : W'),
      IsOpenImmersion ι ∧ QuasiCompact ι ∧ Etale cc ∧ ι.base w' = w ∧
      cc ≫ pullback.fst _ _ ≫ j = ι ≫ c ≫ pullback.fst G zh ∧
      cc ≫ pullback.snd _ _ ≫ ι₀ = ι ≫ c ≫ pullback.snd G zh ∧
      (cc ≫ pullback.fst _ _).base w' = s' ∧ (cc ≫ pullback.snd _ _).base w' = v' := by
  obtain ⟨w1, hw1a, hw1b⟩ := Scheme.Pullback.exists_preimage_pullback
    (f := c ≫ pullback.fst G zh) (g := j) w s' hs'.symm
  let ι1 : pullback (c ≫ pullback.fst G zh) j ⟶ W := pullback.fst _ _
  haveI : IsOpenImmersion ι1 := inferInstance
  haveI : QuasiCompact ι1 := inferInstance
  have hv1 : (ι1 ≫ c ≫ pullback.snd G zh).base w1 = ι₀.base v' := by
    rw [hv']
    show (c ≫ pullback.snd G zh).base ((pullback.fst (c ≫ pullback.fst G zh) j).base w1) = _
    rw [hw1a]
  obtain ⟨w2, hw2a, hw2b⟩ := Scheme.Pullback.exists_preimage_pullback
    (f := ι1 ≫ c ≫ pullback.snd G zh) (g := ι₀) w1 v' hv1
  let ι2 : pullback (ι1 ≫ c ≫ pullback.snd G zh) ι₀ ⟶ pullback (c ≫ pullback.fst G zh) j :=
    pullback.fst _ _
  haveI : IsOpenImmersion ι2 := inferInstance
  haveI : QuasiCompact ι2 := inferInstance
  let πF : pullback (ι1 ≫ c ≫ pullback.snd G zh) ι₀ ⟶ XF := ι2 ≫ pullback.snd _ _
  let πV : pullback (ι1 ≫ c ≫ pullback.snd G zh) ι₀ ⟶ V₀ := pullback.snd _ _
  have hF : πF ≫ j = (ι2 ≫ ι1) ≫ c ≫ pullback.fst G zh := by
    simp only [πF, Category.assoc]
    have := pullback.condition (f := c ≫ pullback.fst G zh) (g := j)
    rw [← this]
  have hV : πV ≫ ι₀ = (ι2 ≫ ι1) ≫ c ≫ pullback.snd G zh := by
    simp only [πV, Category.assoc]
    have := pullback.condition (f := ι1 ≫ c ≫ pullback.snd G zh) (g := ι₀)
    exact this.symm
  have hcond : πF ≫ j ≫ G = πV ≫ ι₀ ≫ zh := by
    calc πF ≫ j ≫ G = (πF ≫ j) ≫ G := (Category.assoc _ _ _).symm
      _ = ((ι2 ≫ ι1) ≫ c ≫ pullback.fst G zh) ≫ G := by rw [hF]
      _ = ((ι2 ≫ ι1) ≫ c ≫ pullback.snd G zh) ≫ zh := by
        simp only [Category.assoc, pullback.condition]
      _ = (πV ≫ ι₀) ≫ zh := by rw [hV]
      _ = πV ≫ ι₀ ≫ zh := Category.assoc _ _ _
  let cc : pullback (ι1 ≫ c ≫ pullback.snd G zh) ι₀ ⟶ pullback (j ≫ G) (ι₀ ≫ zh) :=
    pullback.lift πF πV hcond
  let M : pullback (j ≫ G) (ι₀ ≫ zh) ⟶ pullback G zh :=
    pullback.map (j ≫ G) (ι₀ ≫ zh) G zh j ι₀ (𝟙 A) (by simp) (by simp)
  haveI hM : IsOpenImmersion M :=
    MorphismProperty.pullbackMap (P := @IsOpenImmersion) inferInstance inferInstance
      (by simp) (by simp)
  have hccM : cc ≫ M = (ι2 ≫ ι1) ≫ c := by
    apply pullback.hom_ext
    · simp [cc, M, hF]
    · simp [cc, M, hV]
  haveI : Etale ((ι2 ≫ ι1) ≫ c) := inferInstance
  haveI : Etale (cc ≫ M) := by rw [hccM]; infer_instance
  haveI : Etale cc := Etale.of_comp cc M
  refine ⟨_, ι2 ≫ ι1, cc, w2, inferInstance, inferInstance, inferInstance, ?_, ?_, ?_, ?_, ?_⟩
  · show ι1.base (ι2.base w2) = w
    rw [hw2a]; exact hw1a
  · simp [cc, hF]
  · simp [cc, hV]
  · have h1 : cc ≫ pullback.fst (j ≫ G) (ι₀ ≫ zh) = πF := pullback.lift_fst _ _ _
    rw [h1]
    show (pullback.snd (c ≫ pullback.fst G zh) j).base (ι2.base w2) = s'
    rw [hw2a]; exact hw1b
  · have h1 : cc ≫ pullback.snd (j ≫ G) (ι₀ ≫ zh) = πV := pullback.lift_snd _ _ _
    rw [h1]
    exact hw2b

/-! ### Generic scheme-theoretic lemmas -/

private lemma preimage_zeroLocus_singleton {X Y : Scheme.{u}} (g : X ⟶ Y) (a : Γ(Y, ⊤)) :
    g.base ⁻¹' (Y.zeroLocus {a} : Set Y) = X.zeroLocus {g.appTop a} := by
  ext x
  simp only [Set.mem_preimage, Scheme.mem_zeroLocus_iff, Set.mem_singleton_iff, forall_eq]
  have h := Scheme.preimage_basicOpen g a
  have hx : x ∈ g ⁻¹ᵁ Y.basicOpen a ↔ x ∈ X.basicOpen (g.appTop a) := by rw [h]; exact Iff.rfl
  exact not_congr ((show g x ∈ Y.basicOpen a ↔ x ∈ g ⁻¹ᵁ Y.basicOpen a from Iff.rfl).trans hx)

private lemma zeroLocus_mul_isUnit {X : Scheme.{u}} {c : Γ(X, ⊤)} (hc : IsUnit c) (a : Γ(X, ⊤)) :
    X.zeroLocus {c * a} = X.zeroLocus {a} := by
  ext x
  simp only [Scheme.mem_zeroLocus_iff, Set.mem_singleton_iff, forall_eq,
    Scheme.basicOpen_mul, Scheme.basicOpen_of_isUnit _ hc, top_inf_eq]

private lemma mem_basicOpen_prod {X : Scheme.{u}} {ι : Type*} (s : Finset ι) (f : ι → Γ(X, ⊤))
    (x : X) : x ∈ X.basicOpen (∏ j ∈ s, f j) ↔ ∀ j ∈ s, x ∈ X.basicOpen (f j) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [Scheme.basicOpen_one]
  | insert a s ha ih =>
    rw [Finset.prod_insert ha, Scheme.basicOpen_mul]
    simp [ih]

private lemma isUnit_res_congr {V : Scheme.{u}} {U₁ U₂ : V.Opens} (h : U₁ = U₂) (a : Γ(V, ⊤))
    (h1 : U₁ ≤ ⊤) (h2 : U₂ ≤ ⊤) :
    IsUnit (V.presheaf.map (homOfLE h1).op a) ↔ IsUnit (V.presheaf.map (homOfLE h2).op a) := by
  subst h; rfl

private lemma isUnit_appTop_basicOpen (V : Scheme.{u}) (a : Γ(V, ⊤)) :
    IsUnit ((V.basicOpen a).ι.appTop a) := by
  rw [Scheme.Opens.ι_appTop]
  exact (isUnit_res_congr (Scheme.Opens.ι_image_top _) a _ (RingedSpace.basicOpen_le _ a)).2
    (RingedSpace.isUnit_res_basicOpen V.toRingedSpace a)

/-- A nonempty quasi-compact open subscheme of a variety is a variety. -/
private theorem isVariety_comp_of_isOpenImmersion {k : Type u} [Field k] {W' W : Scheme.{u}}
    (ι : W' ⟶ W) [IsOpenImmersion ι] [QuasiCompact ι] (g : W ⟶ Spec (.of k))
    [AlgebraicGeometry.IsVariety k g] (w' : W') : AlgebraicGeometry.IsVariety k (ι ≫ g) := by
  haveI : Nonempty W' := ⟨w'⟩
  haveI : IsIntegral W' := isIntegral_of_isOpenImmersion ι
  exact AlgebraicGeometry.IsVariety.mk

/-! ### Face morphisms -/

section Face

variable {k : Type u} [Field k] {N : Type} [AddCommGroup N]

private lemma ev_toricMorphism_id {σ τ : Set (ℝ ⊗[ℤ] N)}
    (h : Set.MapsTo ((LinearMap.id : N →ₗ[ℤ] N).baseChange ℝ) τ σ) {S : Scheme.{u}}
    (g : S ⟶ TV k τ) (m' : Module.Dual ℤ N) (hm' : m' ∈ PM σ) (hm'τ : m' ∈ PM τ) :
    ev (g ≫ toricMorphism k ℝ (p := LinearMap.id) (p' := LinearMap.id) LinearMap.id LinearMap.id
      (fun _ _ => rfl) h) m' hm' = ev g m' hm'τ := by
  rw [ev_comp]
  unfold ev
  congr 1
  unfold toricMorphism
  rw [appTop_specMap_inv']
  congr 1
  apply Subtype.ext
  simp [chi, AddMonoidAlgebra.of'_apply]

private lemma pairing_eq_zero_of_mem_basicOpen {σ τ : Set (ℝ ⊗[ℤ] N)}
    (h : Set.MapsTo ((LinearMap.id : N →ₗ[ℤ] N).baseChange ℝ) τ σ) (s' : TV k τ)
    (hs' : s' ∈ PrimeSpectrum.zeroLocus (orbitIdeal k ℝ
      (LinearMap.id : Module.Dual ℤ N →ₗ[ℤ] Module.Dual ℤ N) τ τ :
      Set (supportedSubalgebra k (PM τ))))
    (m' : Module.Dual ℤ N) (hm' : m' ∈ PM σ)
    (hb : (toricMorphism k ℝ (p := LinearMap.id) (p' := LinearMap.id) LinearMap.id LinearMap.id
        (fun _ _ => rfl) h).base s' ∈
      (TV k σ).basicOpen ((Scheme.ΓSpecIso (.of (supportedSubalgebra k (PM σ)))).inv
        (chi k m' hm'))) :
    ∀ u ∈ τ, pairingBaseChange ℝ
      (LinearMap.id : Module.Dual ℤ N →ₗ[ℤ] Module.Dual ℤ N).flip u (1 ⊗ₜ m') = 0 := by
  by_contra hcon
  push Not at hcon
  obtain ⟨u, hu, hne⟩ := hcon
  have hτσ : ∀ v ∈ τ, v ∈ σ := fun v hv => by simpa using h hv
  have hm'τ : m' ∈ PM τ := fun v hv => hm' (hτσ v hv)
  have hmem : chi k m' hm'τ ∈ (orbitIdeal k ℝ
      (LinearMap.id : Module.Dual ℤ N →ₗ[ℤ] Module.Dual ℤ N) τ τ :
      Set (supportedSubalgebra k (PM τ))) :=
    Ideal.subset_span ⟨m', ⟨hm'τ, u, hu, hne⟩, rfl⟩
  have h1 : chi k m' hm'τ ∈ s'.asIdeal := (PrimeSpectrum.mem_zeroLocus _ _).1 hs' hmem
  set j := toricMorphism k ℝ (p := LinearMap.id) (p' := LinearMap.id) LinearMap.id LinearMap.id
        (fun _ _ => rfl) h with hj
  have h2 : s' ∈ (TV k τ).basicOpen (j.appTop ((Scheme.ΓSpecIso (.of
      (supportedSubalgebra k (PM σ)))).inv (chi k m' hm'))) := by
    have e := Scheme.preimage_basicOpen j ((Scheme.ΓSpecIso (.of
      (supportedSubalgebra k (PM σ)))).inv (chi k m' hm'))
    have hb' : s' ∈ j ⁻¹ᵁ (TV k σ).basicOpen ((Scheme.ΓSpecIso (.of
      (supportedSubalgebra k (PM σ)))).inv (chi k m' hm')) := hb
    rw [e] at hb'
    exact hb'
  have h3 : j.appTop ((Scheme.ΓSpecIso (.of (supportedSubalgebra k (PM σ)))).inv
      (chi k m' hm')) = (Scheme.ΓSpecIso (.of (supportedSubalgebra k (PM τ)))).inv
        (chi k m' hm'τ) := by
    have := ev_toricMorphism_id (k := k) h (𝟙 (TV k τ)) m' hm' hm'τ
    rw [Category.id_comp] at this
    exact this
  rw [h3, basicOpen_eq_of_affine] at h2
  exact (PrimeSpectrum.mem_basicOpen _ s').1 h2 h1

private theorem toricMorphism_id_comp' (k : Type*) [CommRing k] {N N' : Type} [AddCommGroup N]
    [AddCommGroup N'] (φ : N →ₗ[ℤ] N') {τ σ : Set (ℝ ⊗[ℤ] N)} {σ' : Set (ℝ ⊗[ℤ] N')}
    (h1 : Set.MapsTo ((LinearMap.id : N →ₗ[ℤ] N).baseChange ℝ) τ σ)
    (h2 : Set.MapsTo (φ.baseChange ℝ) σ σ') (h3 : Set.MapsTo (φ.baseChange ℝ) τ σ') :
    toricMorphism k ℝ (p := LinearMap.id) (p' := LinearMap.id) LinearMap.id LinearMap.id
        (fun _ _ => rfl) h1 ≫
      toricMorphism k ℝ (p := LinearMap.id) (p' := LinearMap.id) φ φ.dualMap (fun _ _ => rfl) h2 =
    toricMorphism k ℝ (p := LinearMap.id) (p' := LinearMap.id) φ φ.dualMap (fun _ _ => rfl) h3 := by
  unfold toricMorphism
  rw [← Spec.map_comp]
  congr 2
  ext x
  simp [AddMonoidAlgebra.mapDomainAlgHom_apply, AddMonoidAlgebra.coeff_mapDomain,
    Finsupp.mapDomain_id]

private theorem toricId_comp_Gtor {n : ℕ} {τ σ : Set (ℝ ⊗[ℤ] N)} (φ : N →ₗ[ℤ] (Fin n → ℤ))
    (h1 : Set.MapsTo ((LinearMap.id : N →ₗ[ℤ] N).baseChange ℝ) τ σ)
    (h2 : Set.MapsTo (φ.baseChange ℝ) σ (orthant n))
    (h3 : Set.MapsTo (φ.baseChange ℝ) τ (orthant n)) :
    toricMorphism k ℝ (p := LinearMap.id) (p' := LinearMap.id) LinearMap.id LinearMap.id
        (fun _ _ => rfl) h1 ≫ Gtor (k := k) φ h2 = Gtor (k := k) φ h3 := by
  unfold Gtor
  rw [← Category.assoc, toricMorphism_id_comp' k φ h1 h2 h3]

/-- The face `σ ∩ m^⊥` of a pointed cone `σ`, as a pointed cone. -/
private def faceCone (σ : _root_.PointedCone ℝ (ℝ ⊗[ℤ] N)) (m : Module.Dual ℤ N) :
    _root_.PointedCone ℝ (ℝ ⊗[ℤ] N) where
  carrier := (σ : Set (ℝ ⊗[ℤ] N)) ∩
    {u | pairingBaseChange ℝ
      (LinearMap.id : Module.Dual ℤ N →ₗ[ℤ] Module.Dual ℤ N).flip u ((1 : ℝ) ⊗ₜ[ℤ] m) = 0}
  add_mem' := fun {a b} ha hb => ⟨σ.add_mem ha.1 hb.1, by
    have h1 : pairingBaseChange ℝ
      (LinearMap.id : Module.Dual ℤ N →ₗ[ℤ] Module.Dual ℤ N).flip a ((1 : ℝ) ⊗ₜ[ℤ] m) = 0 := ha.2
    have h2 : pairingBaseChange ℝ
      (LinearMap.id : Module.Dual ℤ N →ₗ[ℤ] Module.Dual ℤ N).flip b ((1 : ℝ) ⊗ₜ[ℤ] m) = 0 := hb.2
    change pairingBaseChange ℝ
      (LinearMap.id : Module.Dual ℤ N →ₗ[ℤ] Module.Dual ℤ N).flip (a + b) ((1 : ℝ) ⊗ₜ[ℤ] m) = 0
    rw [map_add, LinearMap.add_apply, h1, h2, add_zero]⟩
  zero_mem' := ⟨σ.zero_mem, by
    change pairingBaseChange ℝ
      (LinearMap.id : Module.Dual ℤ N →ₗ[ℤ] Module.Dual ℤ N).flip 0 ((1 : ℝ) ⊗ₜ[ℤ] m) = 0
    rw [map_zero, LinearMap.zero_apply]⟩
  smul_mem' := fun r a ha => ⟨Submodule.smul_mem σ r ha.1, by
    have h1 : pairingBaseChange ℝ
      (LinearMap.id : Module.Dual ℤ N →ₗ[ℤ] Module.Dual ℤ N).flip a ((1 : ℝ) ⊗ₜ[ℤ] m) = 0 := ha.2
    change pairingBaseChange ℝ
      (LinearMap.id : Module.Dual ℤ N →ₗ[ℤ] Module.Dual ℤ N).flip ((r : ℝ) • a)
        ((1 : ℝ) ⊗ₜ[ℤ] m) = 0
    rw [map_smul, LinearMap.smul_apply, h1, smul_zero]⟩

private lemma pair_baseChange {A B : Type} [AddCommGroup A] [AddCommGroup B] (f : A →ₗ[ℤ] B)
    (v : ℝ ⊗[ℤ] A) (m : Module.Dual ℤ B) :
    pairingBaseChange ℝ (LinearMap.id : Module.Dual ℤ B →ₗ[ℤ] Module.Dual ℤ B).flip
      (f.baseChange ℝ v) (1 ⊗ₜ m) =
    pairingBaseChange ℝ (LinearMap.id : Module.Dual ℤ A →ₗ[ℤ] Module.Dual ℤ A).flip v
      (1 ⊗ₜ f.dualMap m) := by
  induction v using TensorProduct.induction_on with
  | zero => simp
  | tmul a n => simp
  | add x y hx hy => simp only [map_add, LinearMap.add_apply, hx, hy]

private lemma appTop_Gtor_coord {n : ℕ} {σ : Set (ℝ ⊗[ℤ] N)} (φ : N →ₗ[ℤ] (Fin n → ℤ))
    (h : Set.MapsTo (φ.baseChange ℝ) σ (orthant n)) (j : Fin n) :
    (Gtor (k := k) φ h).appTop (AffineSpace.coord (Spec (.of k)) (ULift.up j)) =
      (Scheme.ΓSpecIso (.of (supportedSubalgebra k (PM σ)))).inv
        (chi k (φ.dualMap (LinearMap.proj j)) (dualMap_mem_PM φ h (proj_mem_PM_orthant j))) := by
  have := coord_Gtor (k := k) φ h (𝟙 (TV k σ)) j
  rw [Category.id_comp] at this
  rw [this]
  unfold ev
  rfl

private lemma mem_basicOpen_of_coord {S T : Scheme.{u}} {n : ℕ}
    (G : S ⟶ 𝔸(ULift.{u} (Fin n); Spec (.of k))) (zh : T ⟶ 𝔸(ULift.{u} (Fin n); Spec (.of k)))
    (a : S) (b : T) (hab : G.base a = zh.base b) (j : Fin n)
    (hb : b ∈ T.basicOpen (zh.appTop (AffineSpace.coord (Spec (.of k)) (ULift.up j)))) :
    a ∈ S.basicOpen (G.appTop (AffineSpace.coord (Spec (.of k)) (ULift.up j))) := by
  have h1 : b ∈ zh ⁻¹ᵁ (𝔸(ULift.{u} (Fin n); Spec (.of k))).basicOpen
      (AffineSpace.coord (Spec (.of k)) (ULift.up j)) := by
    rw [Scheme.preimage_basicOpen]; exact hb
  have h1' : zh.base b ∈ (𝔸(ULift.{u} (Fin n); Spec (.of k))).basicOpen
      (AffineSpace.coord (Spec (.of k)) (ULift.up j)) := h1
  have h2 : a ∈ G ⁻¹ᵁ (𝔸(ULift.{u} (Fin n); Spec (.of k))).basicOpen
      (AffineSpace.coord (Spec (.of k)) (ULift.up j)) := by
    have : G.base a ∈ (𝔸(ULift.{u} (Fin n); Spec (.of k))).basicOpen
      (AffineSpace.coord (Spec (.of k)) (ULift.up j)) := by rw [hab]; exact h1'
    exact this
  rw [Scheme.preimage_basicOpen] at h2
  exact h2

end Face

/-! ### The permuted basis -/

section PermBasis

variable {n : ℕ}

/-- The basis `u_l = e_{π l}` of `ℤ^n`. -/
private noncomputable def permBasis (π : Fin n ≃ Fin n) : Module.Basis (Fin n) ℤ (Fin n → ℤ) :=
  (Pi.basisFun ℤ (Fin n)).reindex π.symm

private lemma permBasis_apply (π : Fin n ≃ Fin n) (l : Fin n) :
    permBasis π l = Pi.single (π l) 1 := by
  simp [permBasis]

private lemma permBasis_dualBasis (π : Fin n ≃ Fin n) (l : Fin n) :
    (permBasis π).dualBasis l = LinearMap.proj (π l) := by
  ext x
  simp [permBasis, Module.Basis.dualBasis_apply]

private lemma pairing_tmul_proj (a : ℝ) (x : Fin n → ℤ) (j : Fin n) :
    pairingBaseChange ℝ
      (LinearMap.id : Module.Dual ℤ (Fin n → ℤ) →ₗ[ℤ] Module.Dual ℤ (Fin n → ℤ)).flip
      (a ⊗ₜ[ℤ] x) (1 ⊗ₜ LinearMap.proj j) = a * (x j : ℝ) := by
  simp

private lemma eq_sum_pairing (v : ℝ ⊗[ℤ] (Fin n → ℤ)) :
    v = ∑ j : Fin n, (pairingBaseChange ℝ
      (LinearMap.id : Module.Dual ℤ (Fin n → ℤ) →ₗ[ℤ] Module.Dual ℤ (Fin n → ℤ)).flip
      v (1 ⊗ₜ LinearMap.proj j)) • ((1 : ℝ) ⊗ₜ[ℤ] (Pi.single j 1 : Fin n → ℤ)) := by
  induction v using TensorProduct.induction_on with
  | zero => simp
  | tmul a x =>
    simp only [pairing_tmul_proj]
    have h : x = ∑ j, x j • (Pi.single j 1 : Fin n → ℤ) := by
      ext i; simp [Finset.sum_apply, Pi.single_apply]
    conv_lhs => rw [h]
    rw [TensorProduct.tmul_sum]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [TensorProduct.tmul_smul, TensorProduct.smul_tmul', TensorProduct.smul_tmul', zsmul_eq_mul,
      smul_eq_mul, mul_one, mul_comm]
  | add x y hx hy =>
    have e : (∑ j : Fin n, (pairingBaseChange ℝ
        (LinearMap.id : Module.Dual ℤ (Fin n → ℤ) →ₗ[ℤ] Module.Dual ℤ (Fin n → ℤ)).flip
        (x + y) (1 ⊗ₜ LinearMap.proj j)) • ((1 : ℝ) ⊗ₜ[ℤ] (Pi.single j 1 : Fin n → ℤ))) =
        (∑ j : Fin n, (pairingBaseChange ℝ
        (LinearMap.id : Module.Dual ℤ (Fin n → ℤ) →ₗ[ℤ] Module.Dual ℤ (Fin n → ℤ)).flip
        x (1 ⊗ₜ LinearMap.proj j)) • ((1 : ℝ) ⊗ₜ[ℤ] (Pi.single j 1 : Fin n → ℤ))) +
        ∑ j : Fin n, (pairingBaseChange ℝ
        (LinearMap.id : Module.Dual ℤ (Fin n → ℤ) →ₗ[ℤ] Module.Dual ℤ (Fin n → ℤ)).flip
        y (1 ⊗ₜ LinearMap.proj j)) • ((1 : ℝ) ⊗ₜ[ℤ] (Pi.single j 1 : Fin n → ℤ)) := by
      simp only [map_add, LinearMap.add_apply, add_smul, Finset.sum_add_distrib]
    rw [e, ← hx, ← hy]

private lemma mem_tauSet_of_pairing (π : Fin n ≃ Fin n) (r : ℕ) (J : Finset (Fin n))
    (hπ : ∀ l : Fin n, (l : ℕ) < r ↔ π l ∈ J) (v : ℝ ⊗[ℤ] (Fin n → ℤ))
    (hnn : ∀ j, 0 ≤ pairingBaseChange ℝ
      (LinearMap.id : Module.Dual ℤ (Fin n → ℤ) →ₗ[ℤ] Module.Dual ℤ (Fin n → ℤ)).flip
      v (1 ⊗ₜ LinearMap.proj j))
    (hz : ∀ j ∉ J, pairingBaseChange ℝ
      (LinearMap.id : Module.Dual ℤ (Fin n → ℤ) →ₗ[ℤ] Module.Dual ℤ (Fin n → ℤ)).flip
      v (1 ⊗ₜ LinearMap.proj j) = 0) :
    v ∈ tauSet (permBasis π) r := by
  classical
  have hv := eq_sum_pairing v
  rw [hv, ← Equiv.sum_comp π]
  have hmem : ∀ l : Fin n, (pairingBaseChange ℝ
      (LinearMap.id : Module.Dual ℤ (Fin n → ℤ) →ₗ[ℤ] Module.Dual ℤ (Fin n → ℤ)).flip
      v (1 ⊗ₜ LinearMap.proj (π l))) • ((1 : ℝ) ⊗ₜ[ℤ] (Pi.single (π l) 1 : Fin n → ℤ)) ∈
      _root_.PointedCone.hull ℝ ((fun l => (1 : ℝ) ⊗ₜ[ℤ] (permBasis π) l) ''
        {l : Fin n | (l : ℕ) < r}) := by
    intro l
    by_cases hl : (l : ℕ) < r
    · have := Submodule.smul_mem (_root_.PointedCone.hull ℝ ((fun l => (1 : ℝ) ⊗ₜ[ℤ] (permBasis π) l) ''
        {l : Fin n | (l : ℕ) < r}))
        (⟨_, hnn (π l)⟩ : {c : ℝ // 0 ≤ c})
        (Submodule.subset_span ⟨l, hl, rfl⟩ :
          (1 : ℝ) ⊗ₜ[ℤ] (permBasis π) l ∈ _root_.PointedCone.hull ℝ
            ((fun l => (1 : ℝ) ⊗ₜ[ℤ] (permBasis π) l) '' {l : Fin n | (l : ℕ) < r}))
      rw [permBasis_apply] at this
      exact this
    · have : π l ∉ J := fun h => hl ((hπ l).2 h)
      rw [hz _ this, zero_smul]
      exact Submodule.zero_mem _
  exact Submodule.sum_mem _ fun l _ => hmem l

/-- A permutation of `Fin n` carrying the first `|J|` indices onto `J`. -/
private lemma exists_perm (J : Finset (Fin n)) :
    ∃ π : Fin n ≃ Fin n, ∀ l : Fin n, (l : ℕ) < J.card ↔ π l ∈ J := by
  classical
  have hJ : J.card ≤ n := by simpa using Finset.card_le_univ J
  have e1 : {l : Fin n // (l : ℕ) < J.card} ≃ Fin J.card :=
    { toFun := fun l => ⟨l.1, l.2⟩
      invFun := fun i => ⟨⟨i, lt_of_lt_of_le i.2 hJ⟩, i.2⟩
      left_inv := fun l => rfl
      right_inv := fun i => rfl }
  let e : {l : Fin n // (l : ℕ) < J.card} ≃ {l : Fin n // l ∈ J} :=
    e1.trans (J.equivFin.symm)
  refine ⟨e.extendSubtype, fun l => ⟨fun hl => ?_, fun hl => ?_⟩⟩
  · exact e.extendSubtype_mem l hl
  · by_contra h
    exact e.extendSubtype_not_mem l h hl

end PermBasis

/-- The preimage of the support of a prime divisor, from the scheme-theoretic preimage. -/
private lemma preimage_support_eq {B V : Scheme.{u}} (E : Mori.PrimeDivisor B) (q : V ⟶ B)
    (z : Γ(V, ⊤))
    (h : E.idealSheaf.comap q = Scheme.IdealSheafData.ofIdealTop (Ideal.span {z})) :
    q.base ⁻¹' (E.support : Set B) = V.zeroLocus {z} := by
  have := congrArg (fun I : Scheme.IdealSheafData V => (I.support : Set V)) h
  simp only [Scheme.IdealSheafData.support_comap, Scheme.IdealSheafData.coe_support_ofIdealTop,
    Scheme.zeroLocus_span] at this
  exact this

/-- The coordinate bijection `Fin |J| ≃ J` induced by a permutation carrying `{l < |J|}` to `J`. -/
private noncomputable def kappa {n : ℕ} (J : Finset (Fin n)) (π : Fin n ≃ Fin n) (hrn : J.card ≤ n)
    (hπ : ∀ l : Fin n, (l : ℕ) < J.card ↔ π l ∈ J) : Fin J.card ≃ J :=
  Equiv.ofBijective (fun l => ⟨π (Fin.castLE hrn l), (hπ _).1 (by simp [Fin.castLE])⟩)
    ⟨fun a b h => by
      have := congrArg Subtype.val h
      exact Fin.castLE_injective hrn (π.injective this),
     fun j => by
      have hl : ((π.symm j.1 : Fin n) : ℕ) < J.card := (hπ _).2 (by simp)
      exact ⟨⟨(π.symm j.1 : ℕ), hl⟩, Subtype.ext (by simp [Fin.castLE])⟩⟩

private lemma kappa_val {n : ℕ} (J : Finset (Fin n)) (π : Fin n ≃ Fin n) (hrn : J.card ≤ n)
    (hπ : ∀ l : Fin n, (l : ℕ) < J.card ↔ π l ∈ J) (l : Fin J.card) :
    ((kappa J π hrn hπ l : J) : Fin n) = π (Fin.castLE hrn l) := rfl

/-- Lifting an étale morphism to a pullback along a monomorphism. -/
private theorem exists_etale_lift_mono {A Z X Y W : Scheme.{u}} (Ψ : Z ⟶ A) [Mono Ψ]
    (a : X ⟶ Z) (b : Y ⟶ Z) (a' : X ⟶ A) (b' : Y ⟶ A) (ha : a ≫ Ψ = a') (hb : b ≫ Ψ = b')
    (cc : W ⟶ pullback a' b') [Etale cc] :
    ∃ C : W ⟶ pullback a b, Etale C ∧ C ≫ pullback.fst a b = cc ≫ pullback.fst a' b' ∧
      C ≫ pullback.snd a b = cc ≫ pullback.snd a' b' := by
  subst ha hb
  let Linv : pullback (a ≫ Ψ) (b ≫ Ψ) ⟶ pullback a b :=
    pullback.lift (pullback.fst _ _) (pullback.snd _ _)
      ((cancel_mono Ψ).1 (by simpa using pullback.condition (f := a ≫ Ψ) (g := b ≫ Ψ)))
  let L : pullback a b ⟶ pullback (a ≫ Ψ) (b ≫ Ψ) :=
    pullback.lift (pullback.fst _ _) (pullback.snd _ _) (by
      rw [← Category.assoc, pullback.condition, Category.assoc])
  have h1 : Linv ≫ L = 𝟙 _ := by
    apply pullback.hom_ext <;> simp [Linv, L]
  have h2 : L ≫ Linv = 𝟙 _ := by
    apply pullback.hom_ext <;> simp [Linv, L]
  haveI : IsIso Linv := ⟨L, h1, h2⟩
  refine ⟨cc ≫ Linv, inferInstance, ?_, ?_⟩
  · simp [Linv]
  · simp [Linv]

end Recenter

open Recenter in
set_option maxHeartbeats 3200000 in

/-- **Re-centring a toroidal chart.** Let `c` be a toroidal chart of `f : X ⟶ B` with respect to
`(D_X, D_B)`, where `(B, D_B)` is an snc pair and `X` a normal variety, and let `w` be a closed
point of its étale neighbourhood `c.W`. Then there are a face `F` of `c.σ`, a set `J` of
coordinates with `⟨e_j^*, φ_ℝ(F)⟩ = 0` for `j ∉ J`, and a toroidal chart `c'` of `f` at
`pr_X(c.p(w))` whose lattice is `N₁ = {n : ⟨e_j^*, φ(n)⟩ = 0 for j ∉ J}` (through an injective
`ι : c'.N → c.N` with range `N₁`), whose cone is `F` (its image under `ι_ℝ`), whose homomorphism
is `n ↦ (φ(n)_j)_{j ∈ J}` and whose labelling is `c.i` restricted to `J` (through
`κ : Fin c'.n ≃ J`). -/
@[mmp "lem_tsr_ak_recenter"]
public theorem ToroidalChart.exists_recenter {k : Type u} [Field k] [IsAlgClosed k] [CharZero k]
    {X B : Scheme.{u}} {sB : B ⟶ Spec (.of k)} {DB : Divisor B} {f : X ⟶ B} {DX : Divisor X}
    {x : X} (hB : IsSNCPair sB DB) (hX : IsNormalVariety k (f ≫ sB))
    (c : ToroidalChart sB DB f DX x) (w : c.W) (hw : w ∈ closedPoints c.W) :
    letI := c.addCommGroup
    ∃ (F : _root_.PointedCone ℝ (ℝ ⊗[ℤ] c.N)) (J : Finset (Fin c.n)),
      PointedCone.IsExposedFaceOf
        (LinearMap.id : Module.Dual ℤ c.N →ₗ[ℤ] Module.Dual ℤ c.N) F c.σ ∧
      (∀ j ∉ J, ∀ u ∈ F, pairingBaseChange ℝ
        (LinearMap.id : Module.Dual ℤ (Fin c.n → ℤ) →ₗ[ℤ] Module.Dual ℤ (Fin c.n → ℤ)).flip
        (c.φ.baseChange ℝ u) (1 ⊗ₜ LinearMap.proj j) = 0) ∧
      ∃ c' : ToroidalChart sB DB f DX ((c.p ≫ pullback.fst f c.q).base w),
        letI := c'.addCommGroup
        ∃ (ι : c'.N →ₗ[ℤ] c.N) (κ : Fin c'.n ≃ J),
          Function.Injective ι ∧
          Set.range ι = {n : c.N | ∀ j ∉ J, c.φ n j = 0} ∧
          (ι.baseChange ℝ) '' (c'.σ : Set (ℝ ⊗[ℤ] c'.N)) = (F : Set (ℝ ⊗[ℤ] c.N)) ∧
          (∀ (m : c'.N) (l : Fin c'.n), c'.φ m l = c.φ (ι m) (κ l)) ∧
          ∀ l : Fin c'.n, (c'.i l).1 = (c.i (κ l)).1 := by
  classical
  letI := c.addCommGroup
  letI := c.free
  letI := c.finite
  haveI := c.etale_c
  haveI := c.etale_p
  haveI := c.isVariety
  obtain ⟨hXvar, hXnorm⟩ := hX
  set n := c.n with hn
  set φ := c.φ with hφ
  have hsnc := c.isSNCChart
  let s : TV k (c.σ : Set (ℝ ⊗[ℤ] c.N)) := (c.c ≫ pullback.fst _ _).base w
  obtain ⟨m, hm, s', hs'z, hs'eq⟩ :=
    PointedCone.IsRationalPolyhedral.exists_mem_zeroLocus_orbitIdeal_toricMorphism_base_eq
      (k := k) (LinearMap.id : Module.Dual ℤ c.N →ₗ[ℤ] Module.Dual ℤ c.N)
      c.isRationalPolyhedral s
  let F := faceCone c.σ m
  have hFeq : (F : Set (ℝ ⊗[ℤ] c.N)) = (c.σ : Set (ℝ ⊗[ℤ] c.N)) ∩
      {u | pairingBaseChange ℝ (LinearMap.id : Module.Dual ℤ c.N →ₗ[ℤ] Module.Dual ℤ c.N).flip u
        ((1 : ℝ) ⊗ₜ[ℤ] m) = 0} := rfl
  have hFσ : F ≤ c.σ := fun u hu => hu.1
  have hface : PointedCone.IsExposedFaceOf
      (LinearMap.id : Module.Dual ℤ c.N →ₗ[ℤ] Module.Dual ℤ c.N) F c.σ :=
    ⟨(1 : ℝ) ⊗ₜ[ℤ] m, hm, hFeq⟩
  obtain ⟨hFrp, hFsal⟩ := PointedCone.IsExposedFaceOf.isRationalPolyhedral_and_salient hface
    c.isRationalPolyhedral c.salient
  have hFmaps : Set.MapsTo ((LinearMap.id : c.N →ₗ[ℤ] c.N).baseChange ℝ) (F : Set (ℝ ⊗[ℤ] c.N))
      (c.σ : Set (ℝ ⊗[ℤ] c.N)) := fun u hu => by
    rw [LinearMap.baseChange_id]; exact hu.1
  let j := toricMorphism k ℝ (p := (LinearMap.id : Module.Dual ℤ c.N →ₗ[ℤ] Module.Dual ℤ c.N))
    (p' := LinearMap.id) LinearMap.id LinearMap.id (fun _ _ => rfl)
    (σ := (F : Set (ℝ ⊗[ℤ] c.N))) (σ' := (c.σ : Set (ℝ ⊗[ℤ] c.N))) hFmaps
  haveI hjopen : IsOpenImmersion j :=
    (PointedCone.IsRationalPolyhedral.isOpenImmersion_toricMorphism_and_range_eq_basicOpen
      (k := k) (LinearMap.id : Module.Dual ℤ c.N →ₗ[ℤ] Module.Dual ℤ c.N)
      c.isRationalPolyhedral hm).1
  haveI : QuasiCompact j := inferInstance
  let v : c.V := (c.c ≫ pullback.snd _ _).base w
  let J : Finset (Fin c.n) := Finset.univ.filter (fun j => v ∈ c.V.zeroLocus {c.z j})
  have hJ : ∀ j, j ∈ J ↔ v ∈ c.V.zeroLocus {c.z j} := by
    intro j
    rw [Finset.mem_filter]
    exact ⟨fun h => h.2, fun h => ⟨Finset.mem_univ _, h⟩⟩
  let s'' : TV k (F : Set (ℝ ⊗[ℤ] c.N)) := s'
  have hs''z : s'' ∈ PrimeSpectrum.zeroLocus (orbitIdeal k ℝ
      (LinearMap.id : Module.Dual ℤ c.N →ₗ[ℤ] Module.Dual ℤ c.N) (F : Set (ℝ ⊗[ℤ] c.N))
      (F : Set (ℝ ⊗[ℤ] c.N)) : Set (supportedSubalgebra k (PM (F : Set (ℝ ⊗[ℤ] c.N))))) := hs'z
  have hs''eq : j.base s'' = s := hs'eq
  let Gσ : TV k (c.σ : Set (ℝ ⊗[ℤ] c.N)) ⟶ 𝔸(ULift.{u} (Fin c.n); Spec (.of k)) :=
    Gtor (k := k) c.φ c.mapsTo
  let zh : c.V ⟶ 𝔸(ULift.{u} (Fin c.n); Spec (.of k)) :=
    AffineSpace.homOfVector (c.q ≫ sB) (fun j : ULift.{u} (Fin c.n) => c.z j.down)
  let c0 : c.W ⟶ pullback Gσ zh := c.c
  have hGs : Gσ.base s = zh.base v := by
    have hcond : c0 ≫ pullback.fst Gσ zh ≫ Gσ = c0 ≫ pullback.snd Gσ zh ≫ zh := by
      rw [pullback.condition]
    exact congrArg (fun g => g.base w) hcond
  have hvJ : ∀ j ∉ J, v ∈ c.V.basicOpen (c.z j) := by
    intro j hj
    by_contra h
    exact hj ((hJ j).2 ((Scheme.mem_zeroLocus_iff _ _ _).2
      (fun f hf => by rw [Set.mem_singleton_iff.1 hf]; exact h)))
  have hzero : ∀ j ∉ J, ∀ u ∈ F, pairingBaseChange ℝ
      (LinearMap.id : Module.Dual ℤ (Fin c.n → ℤ) →ₗ[ℤ] Module.Dual ℤ (Fin c.n → ℤ)).flip
      (c.φ.baseChange ℝ u) (1 ⊗ₜ LinearMap.proj j) = 0 := by
    intro j hj u hu
    have hvj : v ∈ c.V.basicOpen (c.z j) := hvJ j hj
    have hsj : s ∈ (TV k (c.σ : Set (ℝ ⊗[ℤ] c.N))).basicOpen
        (Gσ.appTop (AffineSpace.coord (Spec (.of k)) (ULift.up j))) := by
      refine mem_basicOpen_of_coord Gσ zh s v hGs j ?_
      rw [show zh.appTop (AffineSpace.coord (Spec (.of k)) (ULift.up j)) = c.z j from
        AffineSpace.homOfVector_appTop_coord _ _ _]
      exact hvj
    rw [appTop_Gtor_coord] at hsj
    have hm' : c.φ.dualMap (LinearMap.proj j) ∈ PM (c.σ : Set (ℝ ⊗[ℤ] c.N)) :=
      dualMap_mem_PM c.φ c.mapsTo (proj_mem_PM_orthant j)
    have := pairing_eq_zero_of_mem_basicOpen (k := k) hFmaps s'' hs''z
      (c.φ.dualMap (LinearMap.proj j)) hm' (by rw [hs''eq]; exact hsj) u hu
    rw [pair_baseChange]
    exact this
  obtain ⟨π, hπ⟩ := exists_perm J
  have hrn : J.card ≤ c.n := by simpa using Finset.card_le_univ J
  let u := permBasis π
  have hφO : Set.MapsTo (c.φ.baseChange ℝ) (F : Set (ℝ ⊗[ℤ] c.N)) (orthant c.n) :=
    c.mapsTo.mono_left (SetLike.coe_subset_coe.2 hFσ)
  have hφτ : Set.MapsTo (c.φ.baseChange ℝ) (F : Set (ℝ ⊗[ℤ] c.N)) (tauSet u J.card) := by
    intro v hv
    exact mem_tauSet_of_pairing π J.card J hπ _ (fun j => hφO hv j) (fun j hj => hzero j hj v hv)
  haveI : IsAffine c.V := hsnc.isAffine
  let a : Γ(c.V, ⊤) := ∏ j ∈ Jᶜ, c.z j
  let V₀ : c.V.Opens := c.V.basicOpen a
  let ι₀ : V₀.toScheme ⟶ c.V := V₀.ι
  have hvV₀ : v ∈ V₀ := (mem_basicOpen_prod _ _ v).2 fun j hj =>
    hvJ j (Finset.mem_compl.1 hj)
  haveI : IsAffine V₀.toScheme := (isAffineOpen_top c.V).basicOpen a
  haveI hι₀qc : QuasiCompact ι₀ := inferInstance
  haveI : IsOpenImmersion ι₀ := inferInstance
  let Q : V₀.toScheme ⟶ B := ι₀ ≫ c.q
  haveI hQe : Etale Q := by
    haveI := hsnc.etale
    infer_instance
  let zS : Fin c.n → Γ(V₀.toScheme, ⊤) := fun j => ι₀.appTop (c.z j)
  have hunit : ∀ j ∉ J, IsUnit (zS j) := by
    intro j hj
    have h1 : IsUnit (ι₀.appTop a) := isUnit_appTop_basicOpen c.V a
    have h2 : zS j ∣ ι₀.appTop a := map_dvd ι₀.appTop.hom
      (Finset.dvd_prod_of_mem c.z (Finset.mem_compl.2 hj))
    exact isUnit_of_dvd_unit h2 h1
  have hsm : Smooth (AffineSpace.homOfVector (Q ≫ sB) (fun j : ULift.{u} (Fin c.n) => zS j.down)) := by
    have : AffineSpace.homOfVector (Q ≫ sB) (fun j : ULift.{u} (Fin c.n) => zS j.down) =
        ι₀ ≫ zh := by
      rw [show ι₀ ≫ zh = AffineSpace.homOfVector (ι₀ ≫ c.q ≫ sB)
        (ι₀.appTop ∘ fun j : ULift.{u} (Fin c.n) => c.z j.down) from
        AffineSpace.comp_homOfVector _ _ _]
      rfl
    rw [this]
    haveI := hsnc.smooth
    infer_instance
  obtain ⟨y, hysm, hystr, hycoord, hyE⟩ := exists_smooth_hom_tau u J.card π (Q ≫ sB) zS
    (fun l hl => hunit _ (fun h => absurd ((hπ l).2 h) (not_lt.2 hl))) hsm
  have hyz : y ≫ PsiTau u J.card k ≫ Eperm (Spec (.of k)) π.symm = ι₀ ≫ zh := by
    rw [hyE, show ι₀ ≫ zh = AffineSpace.homOfVector (ι₀ ≫ c.q ≫ sB)
        (ι₀.appTop ∘ fun j : ULift.{u} (Fin c.n) => c.z j.down) from
        AffineSpace.comp_homOfVector _ _ _]
    rfl
  let v' : V₀.toScheme := ⟨v, hvV₀⟩
  have hv' : ι₀.base v' = (c0 ≫ pullback.snd Gσ zh).base w := rfl
  obtain ⟨W', ι, cc, w', hιo, hιqc, hcc, hιw, hccF, hccV, hcc1, hcc2⟩ :=
    exists_restrict j ι₀ Gσ zh c0 w s'' v' hs''eq hv'
  let XΦ : TV k (F : Set (ℝ ⊗[ℤ] c.N)) ⟶ TV k (tauSet u J.card) :=
    toricMorphism k ℝ (p := LinearMap.id) (p' := LinearMap.id) c.φ c.φ.dualMap (fun _ _ => rfl) hφτ
  haveI : IsOpenImmersion (PsiTau u J.card k) := isOpenImmersion_PsiTau u J.card k
  haveI : IsIso (Eperm (Spec (.of k)) π.symm) := isIso_Eperm _ _
  haveI hmono : Mono (PsiTau u J.card k ≫ Eperm (Spec (.of k)) π.symm) := inferInstance
  have hΨa : XΦ ≫ PsiTau u J.card k ≫ Eperm (Spec (.of k)) π.symm = j ≫ Gσ :=
    (toric_Psi_Eperm u J.card π (fun l => permBasis_dualBasis π l) c.φ hφτ hφO).trans
      (toricId_comp_Gtor c.φ hFmaps c.mapsTo hφO).symm
  haveI := hcc
  obtain ⟨C, hCe, hCfst, hCsnd⟩ := exists_etale_lift_mono
    (PsiTau u J.card k ≫ Eperm (Spec (.of k)) π.symm) XΦ y (j ≫ Gσ) (ι₀ ≫ zh) hΨa hyz cc
  haveI := hιo
  haveI := hιqc
  haveI := hCe
  have hcsnd : c.c ≫ pullback.snd _ _ = c.p ≫ pullback.snd f c.q := c.c_snd
  have hQsB : Q ≫ sB = ι₀ ≫ c.q ≫ sB := Category.assoc _ _ _
  haveI : LocallyOfFiniteType (f ≫ sB) := hXvar.toLocallyOfFiniteType
  haveI hcvar : AlgebraicGeometry.IsVariety k (c.q ≫ sB) := hsnc.isVariety
  haveI hVvar : AlgebraicGeometry.IsVariety k (Q ≫ sB) := by
    rw [hQsB]; exact isVariety_comp_of_isOpenImmersion ι₀ (c.q ≫ sB) v'
  haveI hWvar : AlgebraicGeometry.IsVariety k (ι ≫ c.p ≫ pullback.snd f c.q ≫ c.q ≫ sB) :=
    isVariety_comp_of_isOpenImmersion ι (c.p ≫ pullback.snd f c.q ≫ c.q ≫ sB) w'
  haveI hcpl : LocallyOfFiniteType (c.p ≫ pullback.snd f c.q ≫ c.q ≫ sB) :=
    c.isVariety.toLocallyOfFiniteType
  haveI hWl : LocallyOfFiniteType (ι ≫ c.p ≫ pullback.snd f c.q ≫ c.q ≫ sB) :=
    hWvar.toLocallyOfFiniteType
  haveI hVl : LocallyOfFiniteType (Q ≫ sB) := hVvar.toLocallyOfFiniteType
  have hx' : (c.p ≫ pullback.fst f c.q).base w ∈ closedPoints X := by
    have h3 := (closedPoints_of_locallyOfFiniteType_field k).2.2
      (c.p ≫ pullback.snd f c.q ≫ c.q ≫ sB) (f ≫ sB) (c.p ≫ pullback.fst f c.q)
      (by
        simp only [Category.assoc]
        rw [← Category.assoc (pullback.fst f c.q) f sB, pullback.condition, Category.assoc])
      w (mem_closedPoints_iff.1 hw)
    exact mem_closedPoints_iff.2 h3
  have hw'cl : IsClosed ({w'} : Set W') := by
    have : ({w'} : Set W') = ι.base ⁻¹' {w} := by
      ext y
      simp only [Set.mem_singleton_iff, Set.mem_preimage]
      constructor
      · rintro rfl; exact hιw
      · intro h; exact ι.isOpenEmbedding.injective (h.trans hιw.symm)
    rw [this]
    exact (mem_closedPoints_iff.1 hw).preimage ι.continuous
  have hcsndι : cc ≫ pullback.snd _ _ ≫ ι₀ = ι ≫ c.p ≫ pullback.snd f c.q := by
    rw [hccV]
    exact congrArg (fun g => ι ≫ g) hcsnd
  have hv'cl : v' ∈ closedPoints V₀.toScheme := by
    have h3 := (closedPoints_of_locallyOfFiniteType_field k).2.2
      (ι ≫ c.p ≫ pullback.snd f c.q ≫ c.q ≫ sB) (Q ≫ sB) (cc ≫ pullback.snd _ _)
      (by
        rw [hQsB]
        calc (cc ≫ pullback.snd _ _) ≫ ι₀ ≫ c.q ≫ sB
            = (cc ≫ pullback.snd _ _ ≫ ι₀) ≫ c.q ≫ sB := by simp only [Category.assoc]
          _ = ι ≫ c.p ≫ pullback.snd f c.q ≫ c.q ≫ sB := by rw [hcsndι]; simp only [Category.assoc])
      w' hw'cl
    rw [mem_closedPoints_iff]
    have e : (cc ≫ pullback.snd _ _).base w' = v' := hcc2
    rwa [e] at h3
  have hPcond : (ι ≫ c.p ≫ pullback.fst f c.q) ≫ f = (cc ≫ pullback.snd _ _) ≫ Q := by
    calc (ι ≫ c.p ≫ pullback.fst f c.q) ≫ f = ι ≫ c.p ≫ pullback.snd f c.q ≫ c.q := by
          simp only [Category.assoc, pullback.condition]
      _ = (cc ≫ pullback.snd _ _ ≫ ι₀) ≫ c.q := by rw [hcsndι]; simp only [Category.assoc]
      _ = (cc ≫ pullback.snd _ _) ≫ Q := by simp only [Q, Category.assoc]
  let P : W' ⟶ pullback f Q := pullback.lift (ι ≫ c.p ≫ pullback.fst f c.q) (cc ≫ pullback.snd _ _)
    hPcond
  have hPfst : P ≫ pullback.fst f Q = ι ≫ c.p ≫ pullback.fst f c.q := pullback.lift_fst _ _ _
  have hPsnd : P ≫ pullback.snd f Q = cc ≫ pullback.snd _ _ := pullback.lift_snd _ _ _
  let M' : pullback f Q ⟶ pullback f c.q :=
    pullback.map f Q f c.q (𝟙 X) ι₀ (𝟙 B) (by simp) (by simp [Q])
  haveI hM' : IsOpenImmersion M' :=
    MorphismProperty.pullbackMap (P := @IsOpenImmersion) inferInstance inferInstance
      (by simp) (by simp [Q])
  have hPM : P ≫ M' = ι ≫ c.p := by
    apply pullback.hom_ext
    · simp [M', hPfst]
    · simp only [M', Category.assoc, pullback.lift_snd]
      rw [← Category.assoc, hPsnd, Category.assoc]
      exact hcsndι
  haveI : Etale (P ≫ M') := by rw [hPM]; infer_instance
  haveI hPe : Etale P := Etale.of_comp P M'
  let κ := kappa J π hrn hπ
  have hπκ : ∀ l : Fin J.card, π (Fin.castLE hrn l) ∈ J := fun l => ((κ l).2 : _)
  have hfx : f.base ((c.p ≫ pullback.fst f c.q).base w) = c.q.base v := by
    have hcond : c.p ≫ pullback.fst f c.q ≫ f = c.p ≫ pullback.snd f c.q ≫ c.q := by
      rw [pullback.condition]
    have h1 : (c.p ≫ pullback.fst f c.q ≫ f).base w = (c.p ≫ pullback.snd f c.q ≫ c.q).base w :=
      congrArg (fun g : c.W ⟶ B => g.base w) hcond
    have h2 : v = (c.p ≫ pullback.snd f c.q).base w :=
      congrArg (fun g : c.W ⟶ _ => g.base w) hcsnd
    rw [h2]
    exact h1
  have hsupp : ∀ j : Fin c.n, c.q.base ⁻¹' ((c.i j).1.support : Set B) = c.V.zeroLocus {c.z j} :=
    fun j => preimage_support_eq (c.i j).1 c.q (c.z j) (hsnc.comap_idealSheaf j)
  have hiJ : ∀ j ∈ J, f.base ((c.p ≫ pullback.fst f c.q).base w) ∈ ((c.i j).1.support : Set B) := by
    intro j hj
    rw [hfx]
    have : v ∈ c.q.base ⁻¹' ((c.i j).1.support : Set B) := by
      rw [hsupp]; exact (hJ j).1 hj
    exact this
  let i : Fin J.card → {E : Mori.PrimeDivisor B // E ∈ DB.support ∧
      f.base ((c.p ≫ pullback.fst f c.q).base w) ∈ E.support} :=
    fun l => ⟨(c.i (κ l)).1, (c.i (κ l)).2.1, hiJ _ (κ l).2⟩
  have hi : Function.Injective i := by
    intro a b hab
    have h1 : (c.i (κ a)).1 = (c.i (κ b)).1 := congrArg
      (fun e : {E : Mori.PrimeDivisor B // E ∈ DB.support ∧
        f.base ((c.p ≫ pullback.fst f c.q).base w) ∈ E.support} => e.1) hab
    have h2 : c.i (κ a) = c.i (κ b) := Subtype.ext h1
    have h3 : (κ a : Fin c.n) = κ b := hsnc.injective h2
    exact κ.injective (Subtype.ext h3)
  have hQi : ∀ l : Fin J.card, Q.base ⁻¹' ((i l).1.support : Set B) =
      V₀.toScheme.zeroLocus {y.appTop (tauCoord u J.card k (Fin.castLE hrn l))} := by
    intro l
    rw [hycoord]
    have e : Q.base ⁻¹' ((i l).1.support : Set B) =
        ι₀.base ⁻¹' (c.q.base ⁻¹' ((c.i (κ l)).1.support : Set B)) := rfl
    rw [e, hsupp, preimage_zeroLocus_singleton]
    rfl
  have hQD : Q.base ⁻¹' (DB.supp : Set B) = V₀.toScheme.zeroLocus
      {∏ l : Fin J.card, y.appTop (tauCoord u J.card k (Fin.castLE hrn l))} := by
    have e : Q.base ⁻¹' (DB.supp : Set B) = ι₀.base ⁻¹' (c.q.base ⁻¹' (DB.supp : Set B)) := rfl
    rw [e, hsnc.preimage_supp, preimage_zeroLocus_singleton]
    have h1 : ι₀.appTop (∏ j, c.z j) = ∏ j, zS j := map_prod (ConcreteCategory.hom ι₀.appTop) _ _
    have h2 : ∏ j, zS j = (∏ j ∈ Jᶜ, zS j) * ∏ j ∈ J, zS j :=
      (Finset.prod_compl_mul_prod J zS).symm
    have h3 : ∏ j ∈ J, zS j =
        ∏ l : Fin J.card, y.appTop (tauCoord u J.card k (Fin.castLE hrn l)) := by
      rw [← Finset.prod_coe_sort J zS, ← Equiv.prod_comp κ (fun j : J => zS j)]
      exact Finset.prod_congr rfl (fun l _ => (hycoord _).symm)
    rw [h1, h2, h3]
    exact zeroLocus_mul_isUnit (IsUnit.prod_iff.2 (fun j hj => hunit j (Finset.mem_compl.1 hj))) _
  have hyv₀ : ∀ l : Fin J.card,
      v' ∈ V₀.toScheme.zeroLocus {y.appTop (tauCoord u J.card k (Fin.castLE hrn l))} := by
    intro l
    rw [hycoord, ← preimage_zeroLocus_singleton]
    exact (hJ _).1 (hπκ l)
  let N₁ : Submodule ℤ c.N :=
    { carrier := {m | ∀ j ∉ J, c.φ m j = 0}
      add_mem' := fun {a b} ha hb j hj => by simp [ha j hj, hb j hj]
      zero_mem' := fun j hj => by simp
      smul_mem' := fun r a ha j hj => by simp [ha j hj] }
  have hN₁ : ∀ m, m ∈ N₁ ↔ ∀ l : Fin c.n, J.card ≤ (l : ℕ) → u.dualBasis l (c.φ m) = 0 := by
    intro m
    constructor
    · intro hm l hl
      rw [permBasis_dualBasis]
      exact hm (π l) (fun h => absurd ((hπ l).2 h) (not_lt.2 hl))
    · intro h j hj
      have := h (π.symm j) (not_lt.1 (fun hlt => hj (by simpa using (hπ _).1 hlt)))
      rw [permBasis_dualBasis, Equiv.apply_symm_apply] at this
      exact this
  let φ₁ : N₁ →ₗ[ℤ] (Fin J.card → ℤ) :=
    LinearMap.pi fun l => (LinearMap.proj (π (Fin.castLE hrn l)) : (Fin c.n → ℤ) →ₗ[ℤ] ℤ) ∘ₗ
      c.φ ∘ₗ N₁.subtype
  have hφ₁ : ∀ m l, φ₁ m l = u.dualBasis (Fin.castLE hrn l) (c.φ m) := by
    intro m l
    rw [permBasis_dualBasis]
    rfl
  have hCD : (P ≫ pullback.fst f Q).base ⁻¹' (DX.supp : Set X) =
      (C ≫ pullback.fst XΦ y).base ⁻¹' ((toricBoundary k ℝ
        (LinearMap.id : Module.Dual ℤ c.N →ₗ[ℤ] Module.Dual ℤ c.N) F).support : Set _) := by
    have hb := PointedCone.IsRationalPolyhedral.preimage_toricMorphism_support_toricBoundary
      (k := k) (LinearMap.id : Module.Dual ℤ c.N →ₗ[ℤ] Module.Dual ℤ c.N)
      c.isRationalPolyhedral c.salient hm hFeq
    rw [hPfst, hCfst]
    have hL : (ι ≫ c.p ≫ pullback.fst f c.q).base ⁻¹' (DX.supp : Set X) =
        (cc ≫ pullback.fst (j ≫ Gσ) (ι₀ ≫ zh) ≫ j).base ⁻¹' ((toricBoundary k ℝ
          (LinearMap.id : Module.Dual ℤ c.N →ₗ[ℤ] Module.Dual ℤ c.N) c.σ).support : Set _) := by
      have e1 : (ι ≫ c.p ≫ pullback.fst f c.q).base ⁻¹' (DX.supp : Set X) =
          ι.base ⁻¹' ((c.p ≫ pullback.fst f c.q).base ⁻¹' (DX.supp : Set X)) := rfl
      rw [e1, c.preimage_supp, hccF]
      rfl
    exact hL.trans
      (congrArg (fun T => (cc ≫ pullback.fst (j ≫ Gσ) (ι₀ ≫ zh)).base ⁻¹' T) hb)
  haveI := hXnorm
  have hw'' : w' ∈ closedPoints W' := mem_closedPoints_iff.2 hw'cl
  have hPx : (P ≫ pullback.fst f Q).base w' = (c.p ≫ pullback.fst f c.q).base w := by
    rw [hPfst]
    show (c.p ≫ pullback.fst f c.q).base (ι.base w') = _
    rw [hιw]
  have hPv : (P ≫ pullback.snd f Q).base w' = v' := by rw [hPsnd]; exact hcc2
  have hW'' : AlgebraicGeometry.IsVariety k (P ≫ pullback.snd f Q ≫ Q ≫ sB) := by
    have e : P ≫ pullback.snd f Q ≫ Q ≫ sB = ι ≫ c.p ≫ pullback.snd f c.q ≫ c.q ≫ sB := by
      rw [← Category.assoc P, hPsnd, hQsB]
      have := congrArg (fun g => g ≫ c.q ≫ sB) hcsndι
      simpa only [Category.assoc] using this
    rw [e]; exact hWvar
  have hCsnd' : C ≫ pullback.snd XΦ y = P ≫ pullback.snd f Q := by rw [hCsnd, hPsnd]
  obtain ⟨V', q', b'', z', hchart, σ₁, hσ₁, hσ₁map, hσ₁rp, hσ₁sal, hσ₁surj, W₂, p₂, w₂, cc₂,
      hp₂e, hp₂x, hp₂v, hp₂var, hcc₂e, hcc₂snd, hcc₂D⟩ :=
    exists_toroidalChart_of_smoothCone_pullback hB hXvar DX hx' hrn u
      (PointedCone.hull ℝ ((fun l => (1 : ℝ) ⊗ₜ[ℤ] u l) '' {l : Fin c.n | (l : ℕ) < J.card}))
      rfl (fun l => tauCoord u J.card k l) (fun l => rfl) Q hQe hVvar y hysm hystr hv'cl hyv₀
      i hi hQi hQD F hFrp hFsal c.φ hφτ c.surjective P hPe hw'' hPx hPv hW'' C hCe hCsnd' hCD
      N₁ hN₁ φ₁ hφ₁
  let c' : ToroidalChart sB DB f DX ((c.p ≫ pullback.fst f c.q).base w) :=
    ⟨V', q', b'', J.card, z', i, hchart, N₁, σ₁, hσ₁rp, hσ₁sal, φ₁, hσ₁, hσ₁surj, W₂, p₂,
      hp₂e, w₂, hp₂x, hp₂v, hp₂var, cc₂, hcc₂e, hcc₂snd, hcc₂D⟩
  refine ⟨F, J, hface, hzero, c', N₁.subtype, κ, Subtype.val_injective, ?_, ?_, ?_, ?_⟩
  · ext m
    constructor
    · rintro ⟨⟨m', hm'⟩, rfl⟩
      exact hm'
    · intro hm
      exact ⟨⟨m, hm⟩, rfl⟩
  · exact congrArg (fun C : PointedCone ℝ (ℝ ⊗[ℤ] c.N) => (C : Set (ℝ ⊗[ℤ] c.N))) hσ₁map
  · intro m l
    exact (hφ₁ m l).trans (by rw [permBasis_dualBasis]; rfl)
  · intro l
    rfl

end MMP
