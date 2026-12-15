module
public import Mathlib
public import MMP.Attr

/-!
# The grading action of `𝔾ₘ` on the complement of a vertex

Let `A = ⨁_{e ∈ ℤ} A_e` be a `ℤ`-graded commutative algebra over a commutative ring `R`, let
`A_{>0} = ⨁_{e > 0} A_e` and let `X_A = Spec A ∖ V(A_{>0} A)` be the complement of the vertex.
The group scheme `𝔾ₘ = Spec R[λ, λ⁻¹]` over `Spec R` acts on `Spec A` through the coaction
`x ↦ x ⊗ λ^e` for `x ∈ A_e`: the action `a` satisfies `a^*(x) = λ^e · pr^*(x)` for `x ∈ A_e`.
The projection `Spec A → Spec A_0` is invariant, the open subscheme `X_A` is stable, and the
restricted action on `X_A` is again characterised by `a^*(x) = λ^e · pr^*(x)`.

If `φ : A' → A` is a graded homomorphism with `V(φ(A'_{>0}) A) ⊆ V(A_{>0} A)` (an equality, since
the other inclusion holds for every graded `φ`), then `Spec φ` maps `X_A` into `X_{A'}`, pulling
every `x ∈ A'_e` back to `φ(x)`, and it is equivariant for any two actions on `X_A` and `X_{A'}`
satisfying `a^*(x) = λ^e · pr^*(x)` for homogeneous `x`.

## Main results

* `exists_modObj_compl_zeroLocus_posPart`: the grading action of `𝔾ₘ` on `Spec A` and on the
  complement `X_A` of the vertex, and the equivariance of `Spec φ : X_A → X_{A'}` for a graded
  homomorphism `φ : A' → A` preserving the vertex.

## Implementation notes

* Włodarczyk works over `ℤ`, with `𝔾ₘ = Spec ℤ[λ, λ⁻¹]`; here the grading is by `R`-submodules
  of an `R`-algebra `A` (`GradedAlgebra 𝒜`) for an arbitrary commutative ring `R`, and `𝔾ₘ` is
  the group scheme `Spec R[T, T⁻¹]` over `Spec R` of the Hopf algebra of Laurent polynomials, with
  coordinate `λ = T`. The statement over `ℤ` is the case `R = ℤ`. Actions are
  `CategoryTheory.ModObj` structures in the category of schemes over `Spec R`; `Spec A` lies over
  `Spec R` through `Spec` of the structure map, and `X_A` through its inclusion into `Spec A`.
* `A_{>0} A` is represented by the set `{x | ∃ e > 0, x ∈ A_e}` of its homogeneous generators,
  whose zero locus is `V(A_{>0} A)`.
* The conditions `a^*(x) = λ^e · pr^*(x)` determine the action, so the equivariance of `Spec φ` is
  stated for arbitrary actions on `X_A` and `X_{A'}` satisfying them.

## References

* [J. Włodarczyk, *Functorial resolution except for toroidal locus. Toroidal compactification*]
-/

open CategoryTheory MonoidalCategory CartesianMonoidalCategory AlgebraicGeometry LaurentPolynomial

universe u

namespace MMP

open TensorProduct Limits
open scoped MonObj

private lemma hom_ext_spec {Y : Scheme.{u}} {B : Type u} [CommRing B] {f g : Y ⟶ Spec (.of B)}
    (h : ∀ x : B, f.appTop ((Scheme.ΓSpecIso (.of B)).inv x) =
      g.appTop ((Scheme.ΓSpecIso (.of B)).inv x)) : f = g := by
  apply ext_to_Spec
  ext x
  exact h x

private lemma appTop_comp_apply {X Y Z : Scheme.{u}} (f : X ⟶ Y) (g : Y ⟶ Z) (x : Γ(Z, ⊤)) :
    (f ≫ g).appTop x = f.appTop (g.appTop x) := by
  rw [Scheme.Hom.comp_appTop]; rfl

private lemma appTop_spec_map_inv {R S : Type u} [CommRing R] [CommRing S] (f : R →+* S) (r : R) :
    (Spec.map (CommRingCat.ofHom f)).appTop ((Scheme.ΓSpecIso (.of R)).inv r) =
      (Scheme.ΓSpecIso (.of S)).inv (f r) := by
  have := congrArg (fun g => g r) (Scheme.ΓSpecIso_inv_naturality (CommRingCat.ofHom f))
  exact this.symm

private lemma piso_hom_appTop_inv_includeLeft (R S T : Type u) [CommRing R] [CommRing S]
    [CommRing T] [Algebra R S] [Algebra R T] (s : S) :
    (pullbackSpecIso R S T).hom.appTop ((Scheme.ΓSpecIso (.of (S ⊗[R] T))).inv (s ⊗ₜ 1)) =
      (pullback.fst (Spec.map (CommRingCat.ofHom (algebraMap R S)))
        (Spec.map (CommRingCat.ofHom (algebraMap R T)))).appTop
          ((Scheme.ΓSpecIso (.of S)).inv s) := by
  have h := congrArg (fun f => f.appTop ((Scheme.ΓSpecIso (.of S)).inv s))
    (pullbackSpecIso_inv_fst R S T)
  simp only [appTop_comp_apply] at h
  have h3 : (Spec.map (CommRingCat.ofHom Algebra.TensorProduct.includeLeftRingHom)).appTop
      ((Scheme.ΓSpecIso (.of S)).inv s) = (Scheme.ΓSpecIso (.of (S ⊗[R] T))).inv (s ⊗ₜ 1) :=
    appTop_spec_map_inv (R := S) (S := S ⊗[R] T) Algebra.TensorProduct.includeLeftRingHom s
  rw [← h3, ← h, ← appTop_comp_apply, Iso.hom_inv_id]
  rfl

private lemma piso_hom_appTop_inv_includeRight (R S T : Type u) [CommRing R] [CommRing S]
    [CommRing T] [Algebra R S] [Algebra R T] (t : T) :
    (pullbackSpecIso R S T).hom.appTop ((Scheme.ΓSpecIso (.of (S ⊗[R] T))).inv (1 ⊗ₜ t)) =
      (pullback.snd (Spec.map (CommRingCat.ofHom (algebraMap R S)))
        (Spec.map (CommRingCat.ofHom (algebraMap R T)))).appTop
          ((Scheme.ΓSpecIso (.of T)).inv t) := by
  have h := congrArg (fun f => f.appTop ((Scheme.ΓSpecIso (.of T)).inv t))
    (pullbackSpecIso_inv_snd R S T)
  simp only [appTop_comp_apply] at h
  have h3 : (Spec.map (CommRingCat.ofHom ((Algebra.TensorProduct.includeRight :
      T →ₐ[R] S ⊗[R] T) : T →+* S ⊗[R] T))).appTop
      ((Scheme.ΓSpecIso (.of T)).inv t) = (Scheme.ΓSpecIso (.of (S ⊗[R] T))).inv (1 ⊗ₜ t) :=
    appTop_spec_map_inv (R := T) (S := S ⊗[R] T) _ t
  rw [← h3, ← h, ← appTop_comp_apply, Iso.hom_inv_id]
  rfl

private lemma piso_hom_appTop_inv_tmul (R S T : Type u) [CommRing R] [CommRing S]
    [CommRing T] [Algebra R S] [Algebra R T] (s : S) (t : T) :
    (pullbackSpecIso R S T).hom.appTop ((Scheme.ΓSpecIso (.of (S ⊗[R] T))).inv (s ⊗ₜ t)) =
      (pullback.fst (Spec.map (CommRingCat.ofHom (algebraMap R S)))
        (Spec.map (CommRingCat.ofHom (algebraMap R T)))).appTop
          ((Scheme.ΓSpecIso (.of S)).inv s) *
      (pullback.snd (Spec.map (CommRingCat.ofHom (algebraMap R S)))
        (Spec.map (CommRingCat.ofHom (algebraMap R T)))).appTop
          ((Scheme.ΓSpecIso (.of T)).inv t) := by
  have : s ⊗ₜ[R] t = ((s ⊗ₜ[R] (1 : T)) * ((1 : S) ⊗ₜ[R] t) : S ⊗[R] T) := by
    rw [Algebra.TensorProduct.tmul_mul_tmul, mul_one, one_mul]
  rw [this, map_mul, map_mul, piso_hom_appTop_inv_includeLeft, piso_hom_appTop_inv_includeRight]

section Coaction

variable {R A : Type u} [CommRing R] [CommRing A] [Algebra R A] (𝒜 : ℤ → Submodule R A)
  [GradedAlgebra 𝒜]

private noncomputable def coactionComp (i : ℤ) : 𝒜 i →ₗ[R] R[T;T⁻¹] ⊗[R] A :=
  (TensorProduct.mk R R[T;T⁻¹] A (T i)).comp (𝒜 i).subtype

private lemma coactionComp_one :
    coactionComp 𝒜 0 (GradedMonoid.GOne.one (A := fun i => 𝒜 i)) = 1 := by
  show (T 0 : R[T;T⁻¹]) ⊗ₜ[R] (1 : A) = 1
  rw [T_zero]; rfl

private lemma coactionComp_mul {i j : ℤ} (a : 𝒜 i) (b : 𝒜 j) :
    coactionComp 𝒜 (i + j) (GradedMonoid.GMul.mul (A := fun i => 𝒜 i) a b) =
      coactionComp 𝒜 i a * coactionComp 𝒜 j b := by
  show (T (i+j) : R[T;T⁻¹]) ⊗ₜ[R] ((a : A) * b) =
    ((T i : R[T;T⁻¹]) ⊗ₜ[R] (a : A)) * ((T j : R[T;T⁻¹]) ⊗ₜ[R] (b : A))
  rw [Algebra.TensorProduct.tmul_mul_tmul, T_add]

/-- The coaction `A → R[T;T⁻¹] ⊗ A`, `x ↦ T e ⊗ x` for `x ∈ 𝒜 e`. -/
private noncomputable def coaction : A →ₐ[R] R[T;T⁻¹] ⊗[R] A :=
  (DirectSum.toAlgebra R (fun i => 𝒜 i) (coactionComp 𝒜) (coactionComp_one 𝒜)
    (fun a b => coactionComp_mul 𝒜 a b)).comp
    (DirectSum.decomposeAlgEquiv 𝒜 : A →ₐ[R] _)

private lemma coaction_of_mem {e : ℤ} {x : A} (hx : x ∈ 𝒜 e) :
    coaction 𝒜 x = T e ⊗ₜ x := by
  unfold coaction
  rw [AlgHom.comp_apply]
  have : (DirectSum.decomposeAlgEquiv 𝒜 : A →ₐ[R] _) x =
      DirectSum.of (fun i => 𝒜 i) e ⟨x, hx⟩ := by
    exact DirectSum.decompose_of_mem 𝒜 hx
  rw [this]
  exact DirectSum.toSemiring_of _ (coactionComp_one 𝒜) (fun a b => coactionComp_mul 𝒜 a b) _ _

/-- The action morphism of `𝔾ₘ` on `Spec A`, as a morphism of schemes. -/
private noncomputable def smulLeft :
    pullback (Spec.map (CommRingCat.ofHom (algebraMap R R[T;T⁻¹])))
      (Spec.map (CommRingCat.ofHom (algebraMap R A))) ⟶ Spec (.of A) :=
  (pullbackSpecIso R R[T;T⁻¹] A).hom ≫ Spec.map (CommRingCat.ofHom (coaction 𝒜).toRingHom)

private lemma smulLeft_w :
    smulLeft 𝒜 ≫ Spec.map (CommRingCat.ofHom (algebraMap R A)) =
      pullback.fst _ _ ≫ Spec.map (CommRingCat.ofHom (algebraMap R R[T;T⁻¹])) := by
  unfold smulLeft
  rw [Category.assoc, ← Iso.eq_inv_comp, ← Category.assoc (pullbackSpecIso R R[T;T⁻¹] A).inv,
    pullbackSpecIso_inv_fst, ← Spec.map_comp, ← Spec.map_comp]
  congr 1
  ext r
  show (coaction 𝒜) (algebraMap R A r) = (algebraMap R R[T;T⁻¹] r) ⊗ₜ[R] (1 : A)
  rw [AlgHom.commutes, Algebra.TensorProduct.algebraMap_apply]

private lemma smulLeft_appTop {e : ℤ} {x : A} (hx : x ∈ 𝒜 e) :
    (smulLeft 𝒜).appTop ((Scheme.ΓSpecIso (.of A)).inv x) =
      (pullback.fst (Spec.map (CommRingCat.ofHom (algebraMap R R[T;T⁻¹])))
        (Spec.map (CommRingCat.ofHom (algebraMap R A)))).appTop
          ((Scheme.ΓSpecIso (.of R[T;T⁻¹])).inv (T e)) *
      (pullback.snd (Spec.map (CommRingCat.ofHom (algebraMap R R[T;T⁻¹])))
        (Spec.map (CommRingCat.ofHom (algebraMap R A)))).appTop
          ((Scheme.ΓSpecIso (.of A)).inv x) := by
  unfold smulLeft
  rw [appTop_comp_apply, appTop_spec_map_inv]
  show (pullbackSpecIso R R[T;T⁻¹] A).hom.appTop ((Scheme.ΓSpecIso (.of (R[T;T⁻¹] ⊗[R] A))).inv
    (coaction 𝒜 x)) = _
  rw [coaction_of_mem 𝒜 hx, piso_hom_appTop_inv_tmul]

end Coaction

/-- The group scheme `𝔾ₘ = Spec R[T;T⁻¹]` over `Spec R`. -/
private noncomputable abbrev Gm (R : Type u) [CommRing R] : Over (Spec (.of R)) :=
  (Spec (.of R[T;T⁻¹])).asOver (Spec (.of R))

/-- `Spec A` over `Spec R`. -/
private noncomputable abbrev SpecOver (R A : Type u) [CommRing R] [CommRing A] [Algebra R A] :
    Over (Spec (.of R)) :=
  Over.mk (Spec.map (CommRingCat.ofHom (algebraMap R A)))

/-- The coordinate `λ^e` of `𝔾ₘ` as a global section. -/
private noncomputable def tG (R : Type u) [CommRing R] (e : ℤ) : Γ((Gm R).left, ⊤) :=
  (Scheme.ΓSpecIso (.of R[T;T⁻¹])).inv (T e)

/-- An element of `A` as a global section of `Spec A`. -/
private noncomputable def xA (R : Type u) {A : Type u} [CommRing R] [CommRing A] [Algebra R A]
    (x : A) : Γ((SpecOver R A).left, ⊤) :=
  (Scheme.ΓSpecIso (.of A)).inv x

section Smul

variable {R A : Type u} [CommRing R] [CommRing A] [Algebra R A] (𝒜 : ℤ → Submodule R A)
  [GradedAlgebra 𝒜]

private lemma hom_ext_graded {Y : Scheme.{u}} {f g : Y ⟶ Spec (.of A)}
    (h : ∀ (e : ℤ) (x : A), x ∈ 𝒜 e →
      f.appTop ((Scheme.ΓSpecIso (.of A)).inv x) = g.appTop ((Scheme.ΓSpecIso (.of A)).inv x)) :
    f = g := by
  apply hom_ext_spec
  intro x
  induction x using DirectSum.Decomposition.inductionOn 𝒜 with
  | zero => simp
  | homogeneous hx => exact h _ _ (SetLike.coe_mem _)
  | add x y hx hy => simp only [map_add, hx, hy]

/-- The action morphism of `𝔾ₘ` on `Spec A`, as a morphism in `Over (Spec R)`. -/
private noncomputable def gmSmul : Gm R ⊗ SpecOver R A ⟶ SpecOver R A :=
  Over.homMk (smulLeft 𝒜) (smulLeft_w 𝒜)

private lemma hom_ext_graded' {Y : Scheme.{u}} {f g : Y ⟶ (SpecOver R A).left}
    (h : ∀ (e : ℤ) (x : A), x ∈ 𝒜 e → f.appTop (xA R x) = g.appTop (xA R x)) : f = g :=
  hom_ext_graded 𝒜 h

private lemma gmSmul_appTop {e : ℤ} {x : A} (hx : x ∈ 𝒜 e) :
    (gmSmul 𝒜).left.appTop (xA R x) =
      (fst (Gm R) (SpecOver R A)).left.appTop (tG R e) *
      (snd (Gm R) (SpecOver R A)).left.appTop (xA R x) :=
  smulLeft_appTop 𝒜 hx

end Smul

private lemma T_counit (R : Type u) [CommRing R] (e : ℤ) :
    Coalgebra.counit (R := R) (T e : R[T;T⁻¹]) = 1 := by
  have : (T e : R[T;T⁻¹]) = AddMonoidAlgebra.single e (1:R) := rfl
  rw [this]
  simp

private lemma T_comul (R : Type u) [CommRing R] (e : ℤ) :
    Coalgebra.comul (R := R) (T e : R[T;T⁻¹]) = (T e) ⊗ₜ[R] (T e) := by
  have : (T e : R[T;T⁻¹]) = AddMonoidAlgebra.single e (1:R) := rfl
  rw [this, AddMonoidAlgebra.comul_single]
  simp

private lemma eta_left_appTop (R : Type u) [CommRing R] (e : ℤ) :
    (η[Gm R]).left.appTop (tG R e) = 1 := by
  have h : (Spec.map (CommRingCat.ofHom (Bialgebra.counitAlgHom R R[T;T⁻¹]).toRingHom)).appTop
      ((Scheme.ΓSpecIso (.of R[T;T⁻¹])).inv (T e)) = 1 := by
    rw [appTop_spec_map_inv]
    show (Scheme.ΓSpecIso (.of R)).inv (Coalgebra.counit (R := R) (T e : R[T;T⁻¹])) = 1
    rw [T_counit, map_one]
  exact h

private lemma mu_left_appTop (R : Type u) [CommRing R] (e : ℤ) :
    (μ[Gm R]).left.appTop (tG R e) =
      (fst (Gm R) (Gm R)).left.appTop (tG R e) * (snd (Gm R) (Gm R)).left.appTop (tG R e) := by
  have h : ((pullbackSpecIso R R[T;T⁻¹] R[T;T⁻¹]).hom ≫
      Spec.map (CommRingCat.ofHom (Bialgebra.comulAlgHom R R[T;T⁻¹]).toRingHom)).appTop
      ((Scheme.ΓSpecIso (.of R[T;T⁻¹])).inv (T e)) =
      (pullback.fst (Spec.map (CommRingCat.ofHom (algebraMap R R[T;T⁻¹])))
        (Spec.map (CommRingCat.ofHom (algebraMap R R[T;T⁻¹])))).appTop
          ((Scheme.ΓSpecIso (.of R[T;T⁻¹])).inv (T e)) *
      (pullback.snd (Spec.map (CommRingCat.ofHom (algebraMap R R[T;T⁻¹])))
        (Spec.map (CommRingCat.ofHom (algebraMap R R[T;T⁻¹])))).appTop
          ((Scheme.ΓSpecIso (.of R[T;T⁻¹])).inv (T e)) := by
    rw [appTop_comp_apply, appTop_spec_map_inv]
    show (pullbackSpecIso R R[T;T⁻¹] R[T;T⁻¹]).hom.appTop ((Scheme.ΓSpecIso
      (.of (R[T;T⁻¹] ⊗[R] R[T;T⁻¹]))).inv (Coalgebra.comul (R := R) (T e : R[T;T⁻¹]))) = _
    rw [T_comul, piso_hom_appTop_inv_tmul]
  exact h

/-- Pullback of global sections along a morphism of schemes over `S`. -/
private noncomputable def ap {S : Scheme.{u}} {P Q : Over S} (f : P ⟶ Q) :
    Γ(Q.left, ⊤) →+* Γ(P.left, ⊤) :=
  (Scheme.Hom.appTop f.left).hom

private lemma ap_comp {S : Scheme.{u}} {P Q W : Over S} (f : P ⟶ Q) (g : Q ⟶ W)
    (z : Γ(W.left, ⊤)) : ap (f ≫ g) z = ap f (ap g z) := by
  show Scheme.Hom.appTop (f ≫ g).left z = _
  rw [Over.comp_left]
  exact appTop_comp_apply _ _ _

private lemma ap_congr {S : Scheme.{u}} {P Q : Over S} {f g : P ⟶ Q} (h : f = g)
    (z : Γ(Q.left, ⊤)) : ap f z = ap g z := by rw [h]

section ModObjSection

variable {R A : Type u} [CommRing R] [CommRing A] [Algebra R A] (𝒜 : ℤ → Submodule R A)
  [GradedAlgebra 𝒜]

private lemma hom_ext_graded_over {P : Over (Spec (.of R))} {f g : P ⟶ SpecOver R A}
    (h : ∀ (e : ℤ) (x : A), x ∈ 𝒜 e → ap f (xA R x) = ap g (xA R x)) : f = g :=
  Over.OverMorphism.ext (hom_ext_graded' 𝒜 h)

private lemma ap_gmSmul {e : ℤ} {x : A} (hx : x ∈ 𝒜 e) :
    ap (gmSmul 𝒜) (xA R x) = ap (fst (Gm R) (SpecOver R A)) (tG R e) *
      ap (snd (Gm R) (SpecOver R A)) (xA R x) :=
  gmSmul_appTop 𝒜 hx

private lemma ap_eta (e : ℤ) : ap (η[Gm R]) (tG R e) = 1 := eta_left_appTop R e

private lemma ap_mu (e : ℤ) : ap (μ[Gm R]) (tG R e) =
    ap (fst (Gm R) (Gm R)) (tG R e) * ap (snd (Gm R) (Gm R)) (tG R e) := mu_left_appTop R e

@[instance_reducible]
private noncomputable def gmModObj : ModObj (Gm R) (SpecOver R A) where
  smul := gmSmul 𝒜
  one_smul := by
    show η[Gm R] ▷ SpecOver R A ≫ gmSmul 𝒜 = (λ_ (SpecOver R A)).hom
    refine hom_ext_graded_over 𝒜 (fun e x hx => ?_)
    rw [ap_comp, ap_gmSmul 𝒜 hx, map_mul, ← ap_comp, ← ap_comp,
      whiskerRight_fst, whiskerRight_snd, ap_comp, ap_eta, leftUnitor_hom]
    simp
  mul_smul := by
    show μ[Gm R] ▷ SpecOver R A ≫ gmSmul 𝒜 =
      (α_ (Gm R) (Gm R) (SpecOver R A)).hom ≫ Gm R ◁ gmSmul 𝒜 ≫ gmSmul 𝒜
    refine hom_ext_graded_over 𝒜 (fun e x hx => ?_)
    have e1 : ap (Gm R ◁ gmSmul 𝒜) (ap (fst (Gm R) (SpecOver R A)) (tG R e)) =
        ap (fst (Gm R) (Gm R ⊗ SpecOver R A)) (tG R e) := by
      rw [← ap_comp, whiskerLeft_fst]
    have e2 : ap (Gm R ◁ gmSmul 𝒜) (ap (snd (Gm R) (SpecOver R A)) (xA R x)) =
        ap (snd (Gm R) (Gm R ⊗ SpecOver R A)) (ap (gmSmul 𝒜) (xA R x)) := by
      rw [← ap_comp, whiskerLeft_snd, ap_comp]
    have e3 : ap (α_ (Gm R) (Gm R) (SpecOver R A)).hom
        (ap (fst (Gm R) (Gm R ⊗ SpecOver R A)) (tG R e)) =
        ap (fst (Gm R ⊗ Gm R) (SpecOver R A)) (ap (fst (Gm R) (Gm R)) (tG R e)) := by
      rw [← ap_comp, ← ap_comp, associator_hom_fst]
    have e4 : ap (α_ (Gm R) (Gm R) (SpecOver R A)).hom
        (ap (snd (Gm R) (Gm R ⊗ SpecOver R A)) (ap (fst (Gm R) (SpecOver R A)) (tG R e))) =
        ap (fst (Gm R ⊗ Gm R) (SpecOver R A)) (ap (snd (Gm R) (Gm R)) (tG R e)) := by
      have h := ap_congr (associator_hom_snd_fst (Gm R) (Gm R) (SpecOver R A)) (tG R e)
      simp only [ap_comp] at h
      exact h
    have e5 : ap (α_ (Gm R) (Gm R) (SpecOver R A)).hom
        (ap (snd (Gm R) (Gm R ⊗ SpecOver R A)) (ap (snd (Gm R) (SpecOver R A)) (xA R x))) =
        ap (snd (Gm R ⊗ Gm R) (SpecOver R A)) (xA R x) := by
      have h := ap_congr (associator_hom_snd_snd (Gm R) (Gm R) (SpecOver R A)) (xA R x)
      simp only [ap_comp] at h
      exact h
    rw [ap_comp, ap_gmSmul 𝒜 hx, map_mul, ← ap_comp, ← ap_comp,
      whiskerRight_fst, whiskerRight_snd, ap_comp, ap_mu, map_mul,
      ap_comp, ap_comp, ap_gmSmul 𝒜 hx, map_mul, e1, e2, ap_gmSmul 𝒜 hx, map_mul, map_mul,
      map_mul, e3, e4, e5]
    exact mul_assoc _ _ _

end ModObjSection

section MonoRestrict

variable {C : Type*} [Category C] [MonoidalCategory C] (G : C) [MonObj G] {X Y : C}
  [ModObj G Y] (j : X ⟶ Y) [Mono j] (s : G ⊗ X ⟶ X)
  (hs : s ≫ j = G ◁ j ≫ ModObj.smul (M := G) (X := Y))

/-- A subobject `X ↪ Y` stable under the action of `G` inherits a `G`-action. -/
@[instance_reducible]
private def modObjOfMono : ModObj G X where
  smul := s
  one_smul := by
    show MonObj.one ▷ X ≫ s = (λ_ X).hom
    rw [← cancel_mono j, Category.assoc, hs, ← Category.assoc, ← whisker_exchange,
      Category.assoc, ModObj.one_smul_self, leftUnitor_naturality]
  mul_smul := by
    show MonObj.mul ▷ X ≫ s = (α_ G G X).hom ≫ G ◁ s ≫ s
    rw [← cancel_mono j, Category.assoc, hs, ← Category.assoc, ← whisker_exchange,
      Category.assoc, ModObj.mul_smul_self]
    simp only [Category.assoc]
    rw [← Category.assoc ((G ⊗ G) ◁ j), associator_naturality_right]
    simp only [Category.assoc]
    rw [hs, ← Category.assoc (G ◁ s), ← MonoidalCategory.whiskerLeft_comp, hs,
      MonoidalCategory.whiskerLeft_comp, Category.assoc]

private lemma isModHom_of_mono :
    letI := modObjOfMono G j s hs
    IsModHom G j :=
  letI := modObjOfMono G j s hs
  ⟨hs⟩

end MonoRestrict

section Vertex

variable {R A : Type u} [CommRing R] [CommRing A] [Algebra R A] (𝒜 : ℤ → Submodule R A)
  [GradedAlgebra 𝒜]

/-- The complement `X_A` of the vertex in `Spec A`. -/
private noncomputable def vertexOpen : (Spec (.of A)).Opens :=
  ⟨((Spec (.of A)).zeroLocus (U := ⊤)
        ((Scheme.ΓSpecIso (.of A)).inv '' {x | ∃ e : ℤ, 0 < e ∧ x ∈ 𝒜 e}))ᶜ,
      (Scheme.zeroLocus_isClosed _ _).isOpen_compl⟩

private lemma mem_vertexOpen_map_iff {Y : Scheme.{u}} (f : Y ⟶ Spec (.of A)) (p : Y) :
    f p ∈ vertexOpen 𝒜 ↔ ∃ (e : ℤ) (x : A), 0 < e ∧ x ∈ 𝒜 e ∧
      p ∈ Y.basicOpen (f.appTop ((Scheme.ΓSpecIso (.of A)).inv x)) := by
  show f p ∉ _ ↔ _
  rw [Scheme.mem_zeroLocus_iff]
  push Not
  constructor
  · rintro ⟨_, ⟨x, ⟨e, he, hx⟩, rfl⟩, hmem⟩
    refine ⟨e, x, he, hx, ?_⟩
    have := Scheme.preimage_basicOpen f ((Scheme.ΓSpecIso (.of A)).inv x)
    have h2 : p ∈ f ⁻¹ᵁ (Spec (.of A)).basicOpen ((Scheme.ΓSpecIso (.of A)).inv x) := hmem
    rw [this] at h2
    exact h2
  · rintro ⟨e, x, he, hx, hp⟩
    refine ⟨_, ⟨x, ⟨e, he, hx⟩, rfl⟩, ?_⟩
    have := Scheme.preimage_basicOpen f ((Scheme.ΓSpecIso (.of A)).inv x)
    have h2 : p ∈ f ⁻¹ᵁ (Spec (.of A)).basicOpen ((Scheme.ΓSpecIso (.of A)).inv x) := by
      rw [this]; exact hp
    exact h2

/-- `X_A` as an object over `Spec R`. -/
private noncomputable abbrev XOver : Over (Spec (.of R)) :=
  Over.mk ((vertexOpen 𝒜).ι ≫ Spec.map (CommRingCat.ofHom (algebraMap R A)))

/-- The inclusion `X_A → Spec A` over `Spec R`. -/
private noncomputable def ιOver : XOver 𝒜 ⟶ SpecOver R A :=
  Over.homMk (vertexOpen 𝒜).ι rfl

private lemma isUnit_ap_tG {P : Over (Spec (.of R))} (f : P ⟶ Gm R) (e : ℤ) :
    IsUnit (ap f (tG R e)) := by
  refine IsUnit.map (ap f) ?_
  refine IsUnit.of_mul_eq_one (tG R (-e)) ?_
  show (Scheme.ΓSpecIso (.of R[T;T⁻¹])).inv (T e) * (Scheme.ΓSpecIso (.of R[T;T⁻¹])).inv (T (-e)) = 1
  rw [← map_mul, ← T_add, add_neg_cancel, T_zero, map_one]

private lemma gm_smul_mem (p : (Gm R ⊗ XOver 𝒜).left) :
    ((Gm R ◁ ιOver 𝒜) ≫ gmSmul 𝒜).left p ∈ vertexOpen 𝒜 := by
  have hf : (snd (Gm R) (XOver 𝒜) ≫ ιOver 𝒜).left p ∈ vertexOpen 𝒜 :=
    ((snd (Gm R) (XOver 𝒜)).left p).2
  obtain ⟨e, x, he, hx, hp⟩ := (mem_vertexOpen_map_iff 𝒜 (Y := (Gm R ⊗ XOver 𝒜).left)
    (snd (Gm R) (XOver 𝒜) ≫ ιOver 𝒜).left p).1 hf
  refine (mem_vertexOpen_map_iff 𝒜 (Y := (Gm R ⊗ XOver 𝒜).left)
    ((Gm R ◁ ιOver 𝒜) ≫ gmSmul 𝒜).left p).2 ⟨e, x, he, hx, ?_⟩
  have key : ap ((Gm R ◁ ιOver 𝒜) ≫ gmSmul 𝒜) (xA R x) =
      ap (fst (Gm R) (XOver 𝒜)) (tG R e) * ap (snd (Gm R) (XOver 𝒜) ≫ ιOver 𝒜) (xA R x) := by
    rw [ap_comp, ap_gmSmul 𝒜 hx, map_mul, ← ap_comp, ← ap_comp, whiskerLeft_fst, whiskerLeft_snd]
  have key2 : ((Gm R ◁ ιOver 𝒜) ≫ gmSmul 𝒜).left.appTop ((Scheme.ΓSpecIso (.of A)).inv x) =
      ap (fst (Gm R) (XOver 𝒜)) (tG R e) * ap (snd (Gm R) (XOver 𝒜) ≫ ιOver 𝒜) (xA R x) := key
  rw [key2, Scheme.basicOpen_mul, Scheme.basicOpen_of_isUnit _ (isUnit_ap_tG _ e)]
  exact ⟨trivial, hp⟩

private instance : Mono (ιOver 𝒜) := by
  have : Mono (ιOver 𝒜).left := inferInstanceAs (Mono (vertexOpen 𝒜).ι)
  exact Over.mono_of_mono_left (ιOver 𝒜)

private lemma xSmul_range :
    Set.range ((Gm R ◁ ιOver 𝒜) ≫ gmSmul 𝒜).left ⊆ Set.range (vertexOpen 𝒜).ι := by
  intro y hy
  obtain ⟨p, rfl⟩ := hy
  rw [Scheme.Opens.range_ι]
  exact gm_smul_mem 𝒜 p

/-- The restriction of the action morphism to `X_A`, as a morphism of schemes. -/
private noncomputable def xSmulLeft : (Gm R ⊗ XOver 𝒜).left ⟶ (vertexOpen 𝒜) :=
  IsOpenImmersion.lift (vertexOpen 𝒜).ι ((Gm R ◁ ιOver 𝒜) ≫ gmSmul 𝒜).left (xSmul_range 𝒜)

private lemma xSmulLeft_fac :
    xSmulLeft 𝒜 ≫ (vertexOpen 𝒜).ι = ((Gm R ◁ ιOver 𝒜) ≫ gmSmul 𝒜).left :=
  IsOpenImmersion.lift_fac _ _ _

/-- The action of `𝔾ₘ` on `X_A`: the restriction of the action on `Spec A`. -/
private noncomputable def xSmul : Gm R ⊗ XOver 𝒜 ⟶ XOver 𝒜 :=
  Over.homMk (xSmulLeft 𝒜) (by
    have h := Over.w ((Gm R ◁ ιOver 𝒜) ≫ gmSmul 𝒜)
    calc xSmulLeft 𝒜 ≫ (XOver 𝒜).hom = (xSmulLeft 𝒜 ≫ (vertexOpen 𝒜).ι) ≫ (SpecOver R A).hom :=
          (Category.assoc _ _ _).symm
      _ = ((Gm R ◁ ιOver 𝒜) ≫ gmSmul 𝒜).left ≫ (SpecOver R A).hom := by rw [xSmulLeft_fac]
      _ = _ := h)

private lemma xSmul_fac : xSmul 𝒜 ≫ ιOver 𝒜 = (Gm R ◁ ιOver 𝒜) ≫ gmSmul 𝒜 :=
  Over.OverMorphism.ext (xSmulLeft_fac 𝒜)

/-- The `𝔾ₘ`-action on `X_A`. -/
@[instance_reducible]
private noncomputable def xModObj : ModObj (Gm R) (XOver 𝒜) :=
  letI := gmModObj 𝒜
  modObjOfMono (Gm R) (ιOver 𝒜) (xSmul 𝒜) (xSmul_fac 𝒜)

private lemma ap_xSmul {e : ℤ} {x : A} (hx : x ∈ 𝒜 e) :
    ap (xSmul 𝒜) (ap (ιOver 𝒜) (xA R x)) =
      ap (fst (Gm R) (XOver 𝒜)) (tG R e) *
        ap (snd (Gm R) (XOver 𝒜)) (ap (ιOver 𝒜) (xA R x)) := by
  rw [← ap_comp, xSmul_fac, ap_comp, ap_gmSmul 𝒜 hx, map_mul, ← ap_comp, ← ap_comp,
    whiskerLeft_fst, whiskerLeft_snd, ap_comp]

end Vertex

section Functoriality

variable {R A A' : Type u} [CommRing R] [CommRing A] [Algebra R A] [CommRing A'] [Algebra R A']
  (𝒜 : ℤ → Submodule R A) [GradedAlgebra 𝒜] (𝒜' : ℤ → Submodule R A') [GradedAlgebra 𝒜']
  (φ : 𝒜' →ₐᵍ[R] 𝒜)

private lemma mem_vertexOpen_iff (p : PrimeSpectrum A) :
    (show Spec (.of A) from p) ∈ vertexOpen 𝒜 ↔
      p ∉ PrimeSpectrum.zeroLocus {x : A | ∃ e : ℤ, 0 < e ∧ x ∈ 𝒜 e} := by
  show (show Spec (.of A) from p) ∉ (Spec (.of A)).zeroLocus _ ↔ _
  rw [Spec_zeroLocus_eq_zeroLocus]
  exact Iff.rfl

private lemma specMap_mem_vertexOpen
    (hφ : PrimeSpectrum.zeroLocus (φ '' {x | ∃ e : ℤ, 0 < e ∧ x ∈ 𝒜' e}) ⊆
      PrimeSpectrum.zeroLocus {x | ∃ e : ℤ, 0 < e ∧ x ∈ 𝒜 e})
    (p : PrimeSpectrum A) (hp : (show Spec (.of A) from p) ∈ vertexOpen 𝒜) :
    (Spec.map (CommRingCat.ofHom (φ : A' →+* A))) (show Spec (.of A) from p) ∈
      vertexOpen 𝒜' := by
  have hp' := (mem_vertexOpen_iff 𝒜 p).1 hp
  refine (mem_vertexOpen_iff 𝒜' (PrimeSpectrum.comap (φ : A' →+* A) p)).2 ?_
  intro hmem
  apply hp'
  apply hφ
  rw [PrimeSpectrum.mem_zeroLocus]
  rintro _ ⟨x, hx, rfl⟩
  exact (PrimeSpectrum.mem_zeroLocus _ _).1 hmem hx

/-- `Spec φ` as a morphism over `Spec R`. -/
private noncomputable def specMapOver : SpecOver R A ⟶ SpecOver R A' :=
  Over.homMk (Spec.map (CommRingCat.ofHom (φ : A' →+* A))) (by
    show Spec.map (CommRingCat.ofHom (φ : A' →+* A)) ≫
      Spec.map (CommRingCat.ofHom (algebraMap R A')) = Spec.map (CommRingCat.ofHom (algebraMap R A))
    rw [← Spec.map_comp]
    congr 1
    ext r
    exact φ.commutes r)

private lemma psi_range
    (hφ : PrimeSpectrum.zeroLocus (φ '' {x | ∃ e : ℤ, 0 < e ∧ x ∈ 𝒜' e}) ⊆
      PrimeSpectrum.zeroLocus {x | ∃ e : ℤ, 0 < e ∧ x ∈ 𝒜 e}) :
    Set.range ((vertexOpen 𝒜).ι ≫ Spec.map (CommRingCat.ofHom (φ : A' →+* A))) ⊆
      Set.range (vertexOpen 𝒜').ι := by
  intro y hy
  obtain ⟨q, rfl⟩ := hy
  rw [Scheme.Opens.range_ι]
  exact specMap_mem_vertexOpen 𝒜 𝒜' φ hφ ((vertexOpen 𝒜).ι q) q.2

/-- The map `X_A → X_{A'}` induced by `Spec φ`, as a morphism of schemes. -/
private noncomputable def psiLeft
    (hφ : PrimeSpectrum.zeroLocus (φ '' {x | ∃ e : ℤ, 0 < e ∧ x ∈ 𝒜' e}) ⊆
      PrimeSpectrum.zeroLocus {x | ∃ e : ℤ, 0 < e ∧ x ∈ 𝒜 e}) :
    (vertexOpen 𝒜).toScheme ⟶ (vertexOpen 𝒜').toScheme :=
  IsOpenImmersion.lift (vertexOpen 𝒜').ι
    ((vertexOpen 𝒜).ι ≫ Spec.map (CommRingCat.ofHom (φ : A' →+* A))) (psi_range 𝒜 𝒜' φ hφ)

private lemma psiLeft_fac
    (hφ : PrimeSpectrum.zeroLocus (φ '' {x | ∃ e : ℤ, 0 < e ∧ x ∈ 𝒜' e}) ⊆
      PrimeSpectrum.zeroLocus {x | ∃ e : ℤ, 0 < e ∧ x ∈ 𝒜 e}) :
    psiLeft 𝒜 𝒜' φ hφ ≫ (vertexOpen 𝒜').ι =
      (vertexOpen 𝒜).ι ≫ Spec.map (CommRingCat.ofHom (φ : A' →+* A)) :=
  IsOpenImmersion.lift_fac _ _ _

/-- The morphism `X_A → X_{A'}` over `Spec R`. -/
private noncomputable def psi
    (hφ : PrimeSpectrum.zeroLocus (φ '' {x | ∃ e : ℤ, 0 < e ∧ x ∈ 𝒜' e}) ⊆
      PrimeSpectrum.zeroLocus {x | ∃ e : ℤ, 0 < e ∧ x ∈ 𝒜 e}) :
    XOver 𝒜 ⟶ XOver 𝒜' :=
  Over.homMk (psiLeft 𝒜 𝒜' φ hφ) (by
    have h := Over.w (specMapOver 𝒜 𝒜' φ)
    calc psiLeft 𝒜 𝒜' φ hφ ≫ (XOver 𝒜').hom =
          (psiLeft 𝒜 𝒜' φ hφ ≫ (vertexOpen 𝒜').ι) ≫ (SpecOver R A').hom :=
          (Category.assoc _ _ _).symm
      _ = (vertexOpen 𝒜).ι ≫ (specMapOver 𝒜 𝒜' φ).left ≫ (SpecOver R A').hom := by
          rw [psiLeft_fac, Category.assoc]; rfl
      _ = _ := by rw [h]; rfl)

private lemma psi_fac
    (hφ : PrimeSpectrum.zeroLocus (φ '' {x | ∃ e : ℤ, 0 < e ∧ x ∈ 𝒜' e}) ⊆
      PrimeSpectrum.zeroLocus {x | ∃ e : ℤ, 0 < e ∧ x ∈ 𝒜 e}) :
    psi 𝒜 𝒜' φ hφ ≫ ιOver 𝒜' = ιOver 𝒜 ≫ specMapOver 𝒜 𝒜' φ :=
  Over.OverMorphism.ext (psiLeft_fac 𝒜 𝒜' φ hφ)

private lemma ap_specMapOver (x : A') :
    ap (specMapOver 𝒜 𝒜' φ) (xA R x) = xA R (φ x) :=
  appTop_spec_map_inv (φ : A' →+* A) x

private lemma isModHom_psi
    (hφ : PrimeSpectrum.zeroLocus (φ '' {x | ∃ e : ℤ, 0 < e ∧ x ∈ 𝒜' e}) ⊆
      PrimeSpectrum.zeroLocus {x | ∃ e : ℤ, 0 < e ∧ x ∈ 𝒜 e})
    [ModObj (Gm R) (XOver 𝒜)] [ModObj (Gm R) (XOver 𝒜')]
    (h1 : ∀ (e : ℤ) (x : A), x ∈ 𝒜 e →
      ap (ModObj.smul (M := Gm R) (X := XOver 𝒜)) (ap (ιOver 𝒜) (xA R x)) =
        ap (fst (Gm R) (XOver 𝒜)) (tG R e) *
          ap (snd (Gm R) (XOver 𝒜)) (ap (ιOver 𝒜) (xA R x)))
    (h2 : ∀ (e : ℤ) (x : A'), x ∈ 𝒜' e →
      ap (ModObj.smul (M := Gm R) (X := XOver 𝒜')) (ap (ιOver 𝒜') (xA R x)) =
        ap (fst (Gm R) (XOver 𝒜')) (tG R e) *
          ap (snd (Gm R) (XOver 𝒜')) (ap (ιOver 𝒜') (xA R x))) :
    IsModHom (Gm R) (psi 𝒜 𝒜' φ hφ) := by
  refine ⟨?_⟩
  show ModObj.smul (M := Gm R) (X := XOver 𝒜) ≫ psi 𝒜 𝒜' φ hφ =
    Gm R ◁ psi 𝒜 𝒜' φ hφ ≫ ModObj.smul (M := Gm R) (X := XOver 𝒜')
  rw [← cancel_mono (ιOver 𝒜')]
  refine hom_ext_graded_over 𝒜' (fun e x hx => ?_)
  have key : ap (psi 𝒜 𝒜' φ hφ) (ap (ιOver 𝒜') (xA R x)) = ap (ιOver 𝒜) (xA R (φ x)) := by
    rw [← ap_comp, psi_fac, ap_comp, ap_specMapOver]
  have hmem : φ x ∈ 𝒜 e := φ.map_mem hx
  have e1 : ap (Gm R ◁ psi 𝒜 𝒜' φ hφ) (ap (fst (Gm R) (XOver 𝒜')) (tG R e)) =
      ap (fst (Gm R) (XOver 𝒜)) (tG R e) := by
    rw [← ap_comp, whiskerLeft_fst]
  have e2 : ap (Gm R ◁ psi 𝒜 𝒜' φ hφ)
      (ap (snd (Gm R) (XOver 𝒜')) (ap (ιOver 𝒜') (xA R x))) =
      ap (snd (Gm R) (XOver 𝒜)) (ap (ιOver 𝒜) (xA R (φ x))) := by
    rw [← ap_comp, whiskerLeft_snd, ap_comp, key]
  simp only [Category.assoc, ap_comp]
  rw [key, h1 e (φ x) hmem, h2 e x hx, map_mul, e1, e2]

end Functoriality

section Final

variable {R A : Type u} [CommRing R] [CommRing A] [Algebra R A] (𝒜 : ℤ → Submodule R A)
  [GradedAlgebra 𝒜]

private lemma tG_zero : tG R 0 = 1 := by
  show (Scheme.ΓSpecIso (.of R[T;T⁻¹])).inv (T 0) = 1
  rw [T_zero, map_one]

private lemma gmSmul_invariant :
    (gmSmul 𝒜).left ≫ Spec.map (CommRingCat.ofHom (algebraMap (𝒜 0) A)) =
      (snd (Gm R) (SpecOver R A)).left ≫
        Spec.map (CommRingCat.ofHom (algebraMap (𝒜 0) A)) := by
  apply hom_ext_spec
  intro y
  rw [appTop_comp_apply, appTop_comp_apply, appTop_spec_map_inv]
  have hy : (algebraMap (𝒜 0) A y) ∈ 𝒜 0 := y.2
  have h := ap_gmSmul 𝒜 hy
  rw [tG_zero, map_one, one_mul] at h
  exact h

private lemma isModHom_ιOver :
    letI := gmModObj 𝒜
    letI := xModObj 𝒜
    IsModHom (Gm R) (ιOver 𝒜) := by
  letI := gmModObj 𝒜
  letI := xModObj 𝒜
  exact ⟨xSmul_fac 𝒜⟩

end Final

/-- **The grading action on the complement of a vertex.** Let `A = ⨁_{e ∈ ℤ} A_e` be a `ℤ`-graded
`R`-algebra and `X_A = Spec A ∖ V(A_{>0} A)`. Then `𝔾ₘ = Spec R[λ, λ⁻¹]` acts on `Spec A` with
`a^*(x) = λ^e · pr^*(x)` for `x ∈ A_e`, the projection `Spec A → Spec A_0` is invariant, `X_A` is
stable and the restricted action satisfies `a^*(x) = λ^e · pr^*(x)` for `x ∈ A_e`. If `φ : A' → A`
is a graded homomorphism with `V(φ(A'_{>0}) A) ⊆ V(A_{>0} A)`, then `Spec φ` maps `X_A` into
`X_{A'}`, pulling every `x ∈ A'_e` back to `φ(x)`, equivariantly for any actions on `X_A` and
`X_{A'}` satisfying these formulas. -/
@[mmp "lem_tzn1_cb_blowup_base_change_rees_model_grading_action"]
public theorem exists_modObj_compl_zeroLocus_posPart {R A : Type u} [CommRing R] [CommRing A]
    [Algebra R A] (𝒜 : ℤ → Submodule R A) [GradedAlgebra 𝒜] :
    let X : (Spec (.of A)).Opens := ⟨((Spec (.of A)).zeroLocus (U := ⊤)
        ((Scheme.ΓSpecIso (.of A)).inv '' {x | ∃ e : ℤ, 0 < e ∧ x ∈ 𝒜 e}))ᶜ,
      (Scheme.zeroLocus_isClosed _ _).isOpen_compl⟩
    (∃ (_ : ModObj ((Spec (.of R[T;T⁻¹])).asOver (Spec (.of R)))
        (Over.mk (Spec.map (CommRingCat.ofHom (algebraMap R A)))))
      (_ : ModObj ((Spec (.of R[T;T⁻¹])).asOver (Spec (.of R)))
        (Over.mk (X.ι ≫ Spec.map (CommRingCat.ofHom (algebraMap R A))))),
      (∀ (e : ℤ) (x : A), x ∈ 𝒜 e →
        (ModObj.smul (M := (Spec (.of R[T;T⁻¹])).asOver (Spec (.of R)))
            (X := Over.mk (Spec.map (CommRingCat.ofHom (algebraMap R A))))).left.appTop
            ((Scheme.ΓSpecIso (.of A)).inv x) =
          (fst ((Spec (.of R[T;T⁻¹])).asOver (Spec (.of R)))
              (Over.mk (Spec.map (CommRingCat.ofHom (algebraMap R A))))).left.appTop
              ((Scheme.ΓSpecIso (.of R[T;T⁻¹])).inv (T e)) *
            (snd ((Spec (.of R[T;T⁻¹])).asOver (Spec (.of R)))
              (Over.mk (Spec.map (CommRingCat.ofHom (algebraMap R A))))).left.appTop
              ((Scheme.ΓSpecIso (.of A)).inv x)) ∧
      (ModObj.smul (M := (Spec (.of R[T;T⁻¹])).asOver (Spec (.of R)))
          (X := Over.mk (Spec.map (CommRingCat.ofHom (algebraMap R A))))).left ≫
          Spec.map (CommRingCat.ofHom (algebraMap (𝒜 0) A)) =
        (snd ((Spec (.of R[T;T⁻¹])).asOver (Spec (.of R)))
          (Over.mk (Spec.map (CommRingCat.ofHom (algebraMap R A))))).left ≫
          Spec.map (CommRingCat.ofHom (algebraMap (𝒜 0) A)) ∧
      IsModHom ((Spec (.of R[T;T⁻¹])).asOver (Spec (.of R)))
        (Over.homMk (U := Over.mk (X.ι ≫ Spec.map (CommRingCat.ofHom (algebraMap R A))))
          (V := Over.mk (Spec.map (CommRingCat.ofHom (algebraMap R A)))) X.ι rfl) ∧
      ∀ (e : ℤ) (x : A), x ∈ 𝒜 e →
        (ModObj.smul (M := (Spec (.of R[T;T⁻¹])).asOver (Spec (.of R)))
            (X := Over.mk (X.ι ≫ Spec.map (CommRingCat.ofHom (algebraMap R A))))).left.appTop
            (X.ι.appTop ((Scheme.ΓSpecIso (.of A)).inv x)) =
          (fst ((Spec (.of R[T;T⁻¹])).asOver (Spec (.of R)))
              (Over.mk (X.ι ≫ Spec.map (CommRingCat.ofHom (algebraMap R A))))).left.appTop
              ((Scheme.ΓSpecIso (.of R[T;T⁻¹])).inv (T e)) *
            (snd ((Spec (.of R[T;T⁻¹])).asOver (Spec (.of R)))
              (Over.mk (X.ι ≫ Spec.map (CommRingCat.ofHom (algebraMap R A))))).left.appTop
              (X.ι.appTop ((Scheme.ΓSpecIso (.of A)).inv x))) ∧
    ∀ (A' : Type u) [CommRing A'] [Algebra R A'] (𝒜' : ℤ → Submodule R A') [GradedAlgebra 𝒜']
      (φ : 𝒜' →ₐᵍ[R] 𝒜),
      PrimeSpectrum.zeroLocus (φ '' {x | ∃ e : ℤ, 0 < e ∧ x ∈ 𝒜' e}) ⊆
        PrimeSpectrum.zeroLocus {x | ∃ e : ℤ, 0 < e ∧ x ∈ 𝒜 e} →
      let X' : (Spec (.of A')).Opens := ⟨((Spec (.of A')).zeroLocus (U := ⊤)
          ((Scheme.ΓSpecIso (.of A')).inv '' {x | ∃ e : ℤ, 0 < e ∧ x ∈ 𝒜' e}))ᶜ,
        (Scheme.zeroLocus_isClosed _ _).isOpen_compl⟩
      ∃ ψ : Over.mk (X.ι ≫ Spec.map (CommRingCat.ofHom (algebraMap R A))) ⟶
          Over.mk (X'.ι ≫ Spec.map (CommRingCat.ofHom (algebraMap R A'))),
        ψ.left ≫ X'.ι = X.ι ≫ Spec.map (CommRingCat.ofHom (φ : A' →+* A)) ∧
        (∀ x : A', ψ.left.appTop (X'.ι.appTop ((Scheme.ΓSpecIso (.of A')).inv x)) =
          X.ι.appTop ((Scheme.ΓSpecIso (.of A)).inv (φ x))) ∧
        ∀ [ModObj ((Spec (.of R[T;T⁻¹])).asOver (Spec (.of R)))
            (Over.mk (X.ι ≫ Spec.map (CommRingCat.ofHom (algebraMap R A))))]
          [ModObj ((Spec (.of R[T;T⁻¹])).asOver (Spec (.of R)))
            (Over.mk (X'.ι ≫ Spec.map (CommRingCat.ofHom (algebraMap R A'))))],
          (∀ (e : ℤ) (x : A), x ∈ 𝒜 e →
            (ModObj.smul (M := (Spec (.of R[T;T⁻¹])).asOver (Spec (.of R)))
                (X := Over.mk (X.ι ≫ Spec.map (CommRingCat.ofHom (algebraMap R A))))).left.appTop
                (X.ι.appTop ((Scheme.ΓSpecIso (.of A)).inv x)) =
              (fst ((Spec (.of R[T;T⁻¹])).asOver (Spec (.of R)))
                  (Over.mk (X.ι ≫ Spec.map (CommRingCat.ofHom (algebraMap R A))))).left.appTop
                  ((Scheme.ΓSpecIso (.of R[T;T⁻¹])).inv (T e)) *
                (snd ((Spec (.of R[T;T⁻¹])).asOver (Spec (.of R)))
                  (Over.mk (X.ι ≫ Spec.map (CommRingCat.ofHom (algebraMap R A))))).left.appTop
                  (X.ι.appTop ((Scheme.ΓSpecIso (.of A)).inv x))) →
          (∀ (e : ℤ) (x : A'), x ∈ 𝒜' e →
            (ModObj.smul (M := (Spec (.of R[T;T⁻¹])).asOver (Spec (.of R)))
                (X := Over.mk (X'.ι ≫ Spec.map
                  (CommRingCat.ofHom (algebraMap R A'))))).left.appTop
                (X'.ι.appTop ((Scheme.ΓSpecIso (.of A')).inv x)) =
              (fst ((Spec (.of R[T;T⁻¹])).asOver (Spec (.of R)))
                  (Over.mk (X'.ι ≫ Spec.map
                    (CommRingCat.ofHom (algebraMap R A'))))).left.appTop
                  ((Scheme.ΓSpecIso (.of R[T;T⁻¹])).inv (T e)) *
                (snd ((Spec (.of R[T;T⁻¹])).asOver (Spec (.of R)))
                  (Over.mk (X'.ι ≫ Spec.map
                    (CommRingCat.ofHom (algebraMap R A'))))).left.appTop
                  (X'.ι.appTop ((Scheme.ΓSpecIso (.of A')).inv x))) →
          IsModHom ((Spec (.of R[T;T⁻¹])).asOver (Spec (.of R))) ψ := by
  intro X
  refine ⟨⟨gmModObj 𝒜, xModObj 𝒜, fun e x hx => ap_gmSmul 𝒜 hx, gmSmul_invariant 𝒜,
    isModHom_ιOver 𝒜, fun e x hx => ap_xSmul 𝒜 hx⟩, ?_⟩
  intro A' _ _ 𝒜' _ φ hφ X'
  refine ⟨psi 𝒜 𝒜' φ hφ, psiLeft_fac 𝒜 𝒜' φ hφ, ?_, ?_⟩
  · intro x
    have h := congrArg (fun f => ap f (xA R x)) (psi_fac 𝒜 𝒜' φ hφ)
    simp only [ap_comp, ap_specMapOver] at h
    exact h
  · intro inst1 inst2 h1 h2
    exact @isModHom_psi R A A' _ _ _ _ _ 𝒜 _ 𝒜' _ φ hφ inst1 inst2 h1 h2

end MMP
