module
public import MMP.AlgebraicGeometry.DiagonalizableAction.HomogeneousSections

/-!
# Actions of diagonalizable groups on affine schemes are gradings

Let `M` be a commutative monoid and `D(M) = Spec k[M]` the corresponding diagonalizable monoid
scheme over a field `k` (for a split torus `T`, `M = X(T)`). For a commutative `k`-algebra `A`,
an action of `D(M)` on `Spec A` determines the family of graded pieces
`A_χ = homogeneousSections χ (Spec A) ⊤`, `χ ∈ M`. This assignment is a bijection from actions of
`D(M)` on `Spec A` to `M`-gradings of the `k`-algebra `A`, i.e. families of `k`-subspaces `A_χ`
with `A = ⨁_χ A_χ` and `A_χ A_ψ ⊆ A_{χ + ψ}`.

## Main results

* `homogeneousSections_injective_and_range_eq`: the map sending an action of `Spec k[M]` on
  `Spec A` to its graded pieces (transported to `A` along `Γ(Spec A, ⊤) ≅ A`) is injective, and its
  image is the set of `M`-gradings of `A`.

## Implementation notes

* An action is a `CategoryTheory.ModObj` structure of `Spec k[M]` (a monoid object of
  `Over (Spec k)`) on `Spec A` viewed over `Spec k`; the set of actions is the type of such
  structures.
* A grading is a family `𝒜 : M → Submodule k A` with `DirectSum.IsInternal 𝒜` and
  `SetLike.GradedMonoid 𝒜`, which is the data of a `GradedAlgebra 𝒜`. The graded pieces of an
  action are a priori additive subgroups, so the image is described by the underlying additive
  subgroups of such families. Pieces are taken `k`-linear: an additive grading of a `k`-algebra
  need not consist of `k`-subspaces (`ℂ = ℝ ⊕ iℝ` is a `ℤ/2`-grading of the ring `ℂ`).
* [Wło22] states the result for the torus over `ℂ`; the statement here is for any field `k` and
  any commutative monoid `M`.

## References

* [Wło22] J. Włodarczyk, *Cobordant blow-ups*, arXiv:2203.03090
-/

@[expose] public section

open CategoryTheory MonoidalCategory CartesianMonoidalCategory AlgebraicGeometry Opposite

universe u

namespace MMP

open MonObj

section transfer

variable {C : Type*} [Category C] [MonoidalCategory C]
  {D : Type*} [Category D] [MonoidalCategory D]
  (F : C ⥤ D) [F.Monoidal] [F.Faithful] {G X : C} [MonObj G] (γ₀ : G ⊗ X ⟶ X)
  [MonObj (F.obj G)]
  (hη : η[F.obj G] = Functor.LaxMonoidal.ε F ≫ F.map η[G])
  (hμ : μ[F.obj G] = Functor.LaxMonoidal.μ F G G ≫ F.map μ[G])

include hη in
private theorem one_smul_transfer_iff :
    (η[F.obj G] ▷ F.obj X ≫ (Functor.LaxMonoidal.μ F G X ≫ F.map γ₀) = (λ_ (F.obj X)).hom) ↔
      (η[G] ▷ X ≫ γ₀ = (λ_ X).hom) := by
  rw [hη, comp_whiskerRight, Category.assoc, Functor.LaxMonoidal.μ_natural_left_assoc,
    Functor.LaxMonoidal.left_unitality, ← Functor.map_comp]
  rw [cancel_epi, cancel_epi]
  exact ⟨fun h => F.map_injective h, congrArg _⟩

include hμ in
private theorem mul_smul_transfer_iff :
    (μ[F.obj G] ▷ F.obj X ≫ (Functor.LaxMonoidal.μ F G X ≫ F.map γ₀) =
      (α_ (F.obj G) (F.obj G) (F.obj X)).hom ≫
        F.obj G ◁ (Functor.LaxMonoidal.μ F G X ≫ F.map γ₀) ≫
        (Functor.LaxMonoidal.μ F G X ≫ F.map γ₀)) ↔
      (μ[G] ▷ X ≫ γ₀ = (α_ G G X).hom ≫ G ◁ γ₀ ≫ γ₀) := by
  have h1 : μ[F.obj G] ▷ F.obj X ≫ (Functor.LaxMonoidal.μ F G X ≫ F.map γ₀) =
      Functor.LaxMonoidal.μ F G G ▷ F.obj X ≫ Functor.LaxMonoidal.μ F (G ⊗ G) X ≫
        F.map (μ[G] ▷ X ≫ γ₀) := by
    rw [hμ, comp_whiskerRight, Category.assoc, Functor.LaxMonoidal.μ_natural_left_assoc]
    simp
  have h2 : (α_ (F.obj G) (F.obj G) (F.obj X)).hom ≫
        F.obj G ◁ (Functor.LaxMonoidal.μ F G X ≫ F.map γ₀) ≫
        (Functor.LaxMonoidal.μ F G X ≫ F.map γ₀) =
      Functor.LaxMonoidal.μ F G G ▷ F.obj X ≫ Functor.LaxMonoidal.μ F (G ⊗ G) X ≫
        F.map ((α_ G G X).hom ≫ G ◁ γ₀ ≫ γ₀) := by
    have := Functor.LaxMonoidal.associativity F G G X
    rw [MonoidalCategory.whiskerLeft_comp, Category.assoc]
    rw [Functor.LaxMonoidal.μ_natural_right_assoc, Functor.map_comp, Functor.map_comp,
      ← Category.assoc (Functor.LaxMonoidal.μ F (G ⊗ G) X),
      ← Category.assoc (Functor.LaxMonoidal.μ F G G ▷ _), this]
    simp
  rw [h1, h2, cancel_epi, cancel_epi]
  exact ⟨fun h => F.map_injective h, congrArg _⟩

end transfer

section transfer2

variable {C : Type*} [Category C] [MonoidalCategory C]
  {D : Type*} [Category D] [MonoidalCategory D]
  (F : C ⥤ D) [F.Monoidal] (hF : F.FullyFaithful) (G X : C) [MonObj G]
  [MonObj (F.obj G)]
  (hη : η[F.obj G] = Functor.LaxMonoidal.ε F ≫ F.map η[G])
  (hμ : μ[F.obj G] = Functor.LaxMonoidal.μ F G G ≫ F.map μ[G])

/-- For a fully faithful monoidal functor, module structures upstairs and downstairs
correspond. -/
private def modObjEquivOfFullyFaithful :
    ModObj (F.obj G) (F.obj X) ≃ ModObj G X :=
  haveI : F.Faithful := hF.faithful
  have key : ∀ m : ModObj (F.obj G) (F.obj X),
      Functor.LaxMonoidal.μ F G X ≫
        F.map (hF.preimage ((Functor.Monoidal.μIso F G X).inv ≫ m.smul)) = m.smul := by
    intro m
    rw [hF.map_preimage]
    simp [Functor.Monoidal.μIso]
  { toFun := fun m =>
    { smul := hF.preimage ((Functor.Monoidal.μIso F G X).inv ≫ m.smul)
      one_smul := by
        show η[G] ▷ X ≫ _ = (λ_ X).hom
        refine (one_smul_transfer_iff F _ hη).1 ?_
        rw [key m]
        exact ModObj.one_smul_self (F.obj G) (F.obj X)
      mul_smul := by
        show μ[G] ▷ X ≫ _ = (α_ G G X).hom ≫ G ◁ _ ≫ _
        refine (mul_smul_transfer_iff F _ hμ).1 ?_
        rw [key m]
        exact ModObj.mul_smul_self (F.obj G) (F.obj X) }
    invFun := fun m =>
    { smul := Functor.LaxMonoidal.μ F G X ≫ F.map m.smul
      one_smul := by
        show η[F.obj G] ▷ F.obj X ≫ (Functor.LaxMonoidal.μ F G X ≫ F.map m.smul) =
          (λ_ (F.obj X)).hom
        exact (one_smul_transfer_iff F _ hη).2 (ModObj.one_smul_self G X)
      mul_smul := by
        show μ[F.obj G] ▷ F.obj X ≫ (Functor.LaxMonoidal.μ F G X ≫ F.map m.smul) =
          (α_ (F.obj G) (F.obj G) (F.obj X)).hom ≫
            F.obj G ◁ (Functor.LaxMonoidal.μ F G X ≫ F.map m.smul) ≫
              (Functor.LaxMonoidal.μ F G X ≫ F.map m.smul)
        exact (mul_smul_transfer_iff F _ hμ).2 (ModObj.mul_smul_self G X) }
    left_inv := fun m => by
      apply ModObj.ext
      exact key m
    right_inv := fun m => by
      apply ModObj.ext
      show hF.preimage ((Functor.Monoidal.μIso F G X).inv ≫
        (Functor.LaxMonoidal.μ F G X ≫ F.map m.smul)) = _
      apply hF.map_injective
      rw [hF.map_preimage, ← Functor.Monoidal.μIso_hom, Iso.inv_hom_id_assoc] }

end transfer2

section coaction

open TensorProduct

variable {R : CommRingCat.{u}} (B A : Type u) [CommRing B] [Bialgebra R B] [CommRing A]
  [Algebra R A]

/-- The comonoid `R[M]` seen as a monoid object of `(CommAlgCat R)ᵒᵖ`. -/
private abbrev Gm : Mon (CommAlgCat R)ᵒᵖ :=
  (commBialgCatEquivComonCommAlgCat R).functor.leftOp.obj (op (CommBialgCat.of R B))

/-- A coaction of the bialgebra `B` on the algebra `A`. -/
@[ext]
private structure Coaction where
  δ : A →ₐ[R] B ⊗[R] A
  counit : (Algebra.TensorProduct.map (Bialgebra.counitAlgHom R B) (AlgHom.id R A)).comp δ =
    (Algebra.TensorProduct.lid R A).symm.toAlgHom
  coassoc : (Algebra.TensorProduct.map (Bialgebra.comulAlgHom R B) (AlgHom.id R A)).comp δ =
    ((Algebra.TensorProduct.assoc R R R B B A).symm.toAlgHom).comp
      ((Algebra.TensorProduct.map (AlgHom.id R B) δ).comp δ)

private theorem unop_hom_congr {X Y : (CommAlgCat R)ᵒᵖ} {f g : X ⟶ Y} (h : f = g) :
    f.unop.hom = g.unop.hom := by rw [h]

private def modObjEquivCoaction :
    ModObj (Gm (R := R) B).X (op (CommAlgCat.of R A)) ≃ Coaction (R := R) B A where
  toFun m :=
    { δ := m.smul.unop.hom
      counit := by
        letI := m
        have h := ModObj.one_smul_self (Gm (R := R) B).X (op (CommAlgCat.of R A))
        exact unop_hom_congr h
      coassoc := by
        letI := m
        have h := ModObj.mul_smul_self (Gm (R := R) B).X (op (CommAlgCat.of R A))
        exact unop_hom_congr h }
  invFun c :=
    { smul := (CommAlgCat.ofHom c.δ).op
      one_smul := by
        show η[(Gm (R := R) B).X] ▷ op (CommAlgCat.of R A) ≫ (CommAlgCat.ofHom c.δ).op =
          (λ_ (op (CommAlgCat.of R A))).hom
        exact Quiver.Hom.unop_inj (CommAlgCat.hom_ext c.counit)
      mul_smul := by
        show μ[(Gm (R := R) B).X] ▷ op (CommAlgCat.of R A) ≫ (CommAlgCat.ofHom c.δ).op =
          (α_ ((Gm (R := R) B).X) ((Gm (R := R) B).X) (op (CommAlgCat.of R A))).hom ≫
            (Gm (R := R) B).X ◁ (CommAlgCat.ofHom c.δ).op ≫ (CommAlgCat.ofHom c.δ).op
        exact Quiver.Hom.unop_inj (CommAlgCat.hom_ext c.coassoc) }
  left_inv m := by
    apply ModObj.ext
    rfl
  right_inv c := rfl

/-- Actions of `Spec B` on `Spec A` over `Spec R` are the same as module structures on the
corresponding objects of `(CommAlgCat R)ᵒᵖ`. -/
private noncomputable def modObjEquivModObj :
    ModObj ((Spec (.of B)).asOver (Spec R)) ((Spec (.of A)).asOver (Spec R)) ≃
      ModObj (Gm (R := R) B).X (op (CommAlgCat.of R A)) :=
  letI : MonObj ((algSpec R).obj (Gm (R := R) B).X) :=
    (instMonObjSpecAsOverSpec : MonObj ((Spec (.of B)).asOver (Spec R)))
  modObjEquivOfFullyFaithful (algSpec R) algSpec.fullyFaithful (Gm (R := R) B).X
    (op (CommAlgCat.of R A)) rfl rfl

/-- Actions of `Spec B` on `Spec A` over `Spec R` are the same as coactions of `B` on `A`. -/
private noncomputable def modObjEquivCoactionSpec :
    ModObj ((Spec (.of B)).asOver (Spec R)) ((Spec (.of A)).asOver (Spec R)) ≃
      Coaction (R := R) B A :=
  (modObjEquivModObj B A).trans (modObjEquivCoaction B A)

private theorem smul_left (m : ModObj ((Spec (.of B)).asOver (Spec R))
    ((Spec (.of A)).asOver (Spec R))) :
    (@ModObj.smul _ _ _ _ _ _ _ _ _ m).left =
      (pullbackSpecIso R B A).hom ≫
        Spec.map (CommRingCat.ofHom (modObjEquivCoactionSpec B A m).δ.toRingHom) := by
  have h : m = (modObjEquivModObj B A).symm (modObjEquivModObj B A m) := by simp
  have h2 := congrArg (fun x : ModObj ((Spec (.of B)).asOver (Spec R))
    ((Spec (.of A)).asOver (Spec R)) => (@ModObj.smul _ _ _ _ _ _ _ _ _ x).left) h
  refine h2.trans ?_
  rfl

end coaction

private theorem restr_top_injective {P : Scheme.{u}} (U : P.Opens) (hU : U = ⊤) :
    Function.Injective (P.presheaf.map (homOfLE (le_top : U ≤ ⊤)).op) := by
  subst hU
  have : (homOfLE (le_top : (⊤ : P.Opens) ≤ ⊤)) = 𝟙 _ := rfl
  rw [this, op_id, P.presheaf.map_id]
  exact fun _ _ h => h

private theorem mem_aux {P Y : Scheme.{u}} (a pr : P ⟶ Y) (c0 : Γ(P, ⊤)) (x : Γ(Y, ⊤)) :
    ((a.app ⊤ ≫ P.presheaf.map (homOfLE (inf_le_left : a ⁻¹ᵁ ⊤ ⊓ pr ⁻¹ᵁ ⊤ ≤ a ⁻¹ᵁ ⊤)).op) x =
      (P.presheaf.map (homOfLE (le_top : a ⁻¹ᵁ ⊤ ⊓ pr ⁻¹ᵁ ⊤ ≤ ⊤)).op c0) *
        (pr.app ⊤ ≫ P.presheaf.map
          (homOfLE (inf_le_right : a ⁻¹ᵁ ⊤ ⊓ pr ⁻¹ᵁ ⊤ ≤ pr ⁻¹ᵁ ⊤)).op) x) ↔
      a.appTop x = c0 * pr.appTop x := by
  have hO : a ⁻¹ᵁ ⊤ ⊓ pr ⁻¹ᵁ ⊤ = ⊤ := by simp
  have e1 : (a.app ⊤ ≫ P.presheaf.map
      (homOfLE (inf_le_left : a ⁻¹ᵁ ⊤ ⊓ pr ⁻¹ᵁ ⊤ ≤ a ⁻¹ᵁ ⊤)).op) x =
      P.presheaf.map (homOfLE (le_top : a ⁻¹ᵁ ⊤ ⊓ pr ⁻¹ᵁ ⊤ ≤ ⊤)).op (a.appTop x) := rfl
  have e2 : (pr.app ⊤ ≫ P.presheaf.map
      (homOfLE (inf_le_right : a ⁻¹ᵁ ⊤ ⊓ pr ⁻¹ᵁ ⊤ ≤ pr ⁻¹ᵁ ⊤)).op) x =
      P.presheaf.map (homOfLE (le_top : a ⁻¹ᵁ ⊤ ⊓ pr ⁻¹ᵁ ⊤ ≤ ⊤)).op (pr.appTop x) := rfl
  rw [e1, e2, ← map_mul, (restr_top_injective _ hO).eq_iff]

private theorem appTop_injective {P Q : Scheme.{u}} (e : P ≅ Q) :
    Function.Injective (ConcreteCategory.hom e.hom.appTop) := by
  have : IsIso e.hom.appTop := by
    have := Scheme.Γ.map_isIso e.hom.op
    exact this
  exact (ConcreteCategory.bijective_of_isIso e.hom.appTop).1

private theorem mem_aux2 {P : Scheme.{u}} {A' B' T : CommRingCat.{u}} (e : P ≅ Spec T)
    (φ ψ : A' ⟶ T) (ιB : B' ⟶ T) (a pr : P ⟶ Spec A') (fs : P ⟶ Spec B')
    (ha : a = e.hom ≫ Spec.map φ) (hpr : pr = e.hom ≫ Spec.map ψ)
    (hfs : fs = e.hom ≫ Spec.map ιB) (x : Γ(Spec A', ⊤)) (b : B') :
    a.appTop x = (fs.appTop ((Scheme.ΓSpecIso B').inv b)) * pr.appTop x ↔
      φ ((Scheme.ΓSpecIso A').hom x) = ιB b * ψ ((Scheme.ΓSpecIso A').hom x) := by
  have h1 : ∀ {Q : Scheme.{u}} (f : Spec T ⟶ Q) (y : Γ(Q, ⊤)),
      (e.hom ≫ f).appTop y = e.hom.appTop (f.appTop y) := by
    intro Q f y
    rw [Scheme.Hom.comp_appTop]
    rfl
  have h2 : ∀ {A'' : CommRingCat.{u}} (φ : A'' ⟶ T) (y : Γ(Spec A'', ⊤)),
      (Scheme.ΓSpecIso T).hom ((Spec.map φ).appTop y) = φ ((Scheme.ΓSpecIso A'').hom y) := by
    intro A'' φ y
    have := Scheme.ΓSpecIso_naturality φ
    exact congr($(this) y)
  rw [ha, hpr, hfs, h1, h1, h1, ← map_mul, (appTop_injective e).eq_iff,
    ← (ConcreteCategory.bijective_of_isIso (Scheme.ΓSpecIso T).hom).1.eq_iff, map_mul, h2, h2, h2]
  have h3 : (Scheme.ΓSpecIso B').hom ((Scheme.ΓSpecIso B').inv b) = b := by simp
  rw [h3]

section alg

open TensorProduct

variable {k : Type*} [CommRing k] {M : Type*} [AddCommMonoid M] [DecidableEq M] {A : Type*}
  [CommRing A] [Algebra k A]

/-- The monomial `χ` in `k[M]`. -/
private noncomputable abbrev mono (k : Type*) [CommRing k] {M : Type*} [AddCommMonoid M]
    (χ : M) : AddMonoidAlgebra k M := AddMonoidAlgebra.single χ 1

/-- The coefficients of a tensor in `k[M] ⊗ N`. -/
private noncomputable def coeffs (k : Type*) [CommRing k] (M : Type*) [AddCommMonoid M]
    [DecidableEq M] (N : Type*) [AddCommGroup N] [Module k N] :
    AddMonoidAlgebra k M ⊗[k] N ≃ₗ[k] (M →₀ N) :=
  (TensorProduct.congr (AddMonoidAlgebra.coeffLinearEquiv (R := k) (M := M))
    (LinearEquiv.refl k N)).trans (TensorProduct.finsuppScalarLeft k N M)

private theorem coeffs_tmul_single {N : Type*} [AddCommGroup N] [Module k N] (χ : M) (r : k)
    (a : N) :
    coeffs k M N (AddMonoidAlgebra.single χ r ⊗ₜ[k] a) = Finsupp.single χ (r • a) := by
  simp [coeffs, TensorProduct.finsuppScalarLeft_apply_tmul]

private theorem coeffs_tmul_mono {N : Type*} [AddCommGroup N] [Module k N] (χ : M) (a : N) :
    coeffs k M N (mono k χ ⊗ₜ[k] a) = Finsupp.single χ a := by
  simp [coeffs_tmul_single]

private theorem tensor_induction {N : Type*} [AddCommGroup N] [Module k N]
    {P : AddMonoidAlgebra k M ⊗[k] N → Prop} (h0 : P 0)
    (hadd : ∀ x y, P x → P y → P (x + y))
    (hs : ∀ (χ : M) (r : k) (a : N), P (AddMonoidAlgebra.single χ r ⊗ₜ[k] a))
    (z : AddMonoidAlgebra k M ⊗[k] N) : P z := by
  refine TensorProduct.induction_on z h0 (fun b a => ?_) hadd
  induction b using AddMonoidAlgebra.induction_linear with
  | zero => simpa using h0
  | add x y hx hy => simpa [add_tmul] using hadd _ _ hx hy
  | single χ r => exact hs χ r a

private theorem sum_coeffs (z : AddMonoidAlgebra k M ⊗[k] A) :
    (coeffs k M A z).sum (fun _ b => b) =
      Algebra.TensorProduct.lid k A
        (Algebra.TensorProduct.map (Bialgebra.counitAlgHom k (AddMonoidAlgebra k M))
          (AlgHom.id k A) z) := by
  induction z using tensor_induction with
  | h0 => simp
  | hadd x y hx hy =>
    rw [map_add, Finsupp.sum_add_index' (by simp) (by simp), hx, hy]
    simp
  | hs χ r a =>
    rw [coeffs_tmul_single, Finsupp.sum_single_index (by simp)]
    simp

/-- The homogeneous component of degree `χ` of a coaction. -/
private noncomputable def piece (δ : A →ₐ[k] AddMonoidAlgebra k M ⊗[k] A) (χ : M) :
    Submodule k A :=
  LinearMap.eqLocus δ.toLinearMap (TensorProduct.mk k (AddMonoidAlgebra k M) A (mono k χ))

private theorem mem_piece {δ : A →ₐ[k] AddMonoidAlgebra k M ⊗[k] A} {χ : M} {a : A} :
    a ∈ piece δ χ ↔ δ a = mono k χ ⊗ₜ[k] a := Iff.rfl

private theorem comul_single_eq (χ : M) (r : k) :
    Bialgebra.comulAlgHom k (AddMonoidAlgebra k M) (AddMonoidAlgebra.single χ r) =
      mono k χ ⊗ₜ[k] AddMonoidAlgebra.single χ r := by
  simp

private theorem coeffs_assoc_comul (z : AddMonoidAlgebra k M ⊗[k] A) (ψ : M) :
    coeffs k M (AddMonoidAlgebra k M ⊗[k] A)
      (Algebra.TensorProduct.assoc k k k (AddMonoidAlgebra k M) (AddMonoidAlgebra k M) A
        (Algebra.TensorProduct.map (Bialgebra.comulAlgHom k (AddMonoidAlgebra k M))
          (AlgHom.id k A) z)) ψ = mono k ψ ⊗ₜ[k] coeffs k M A z ψ := by
  induction z using tensor_induction with
  | h0 => simp
  | hadd x y hx hy =>
    simp only [map_add, Finsupp.add_apply, hx, hy, tmul_add]
  | hs χ r a =>
    rw [Algebra.TensorProduct.map_tmul, comul_single_eq]
    simp only [AlgHom.id_apply]
    rw [Algebra.TensorProduct.assoc_tmul, coeffs_tmul_mono, coeffs_tmul_single]
    by_cases h : χ = ψ
    · subst h
      simp [TensorProduct.smul_tmul', AddMonoidAlgebra.smul_single]
    · simp [Finsupp.single_apply, h]

private theorem coeffs_map_id (δ : A →ₐ[k] AddMonoidAlgebra k M ⊗[k] A)
    (z : AddMonoidAlgebra k M ⊗[k] A) (ψ : M) :
    coeffs k M (AddMonoidAlgebra k M ⊗[k] A)
      (Algebra.TensorProduct.map (AlgHom.id k (AddMonoidAlgebra k M)) δ z) ψ =
      δ (coeffs k M A z ψ) := by
  induction z using tensor_induction with
  | h0 => simp
  | hadd x y hx hy =>
    simp only [map_add, Finsupp.add_apply, hx, hy]
  | hs χ r a =>
    rw [Algebra.TensorProduct.map_tmul, AlgHom.id_apply, coeffs_tmul_single, coeffs_tmul_single]
    by_cases h : χ = ψ
    · subst h
      simp
    · simp [Finsupp.single_apply, h]

private theorem coeffs_mem_piece (δ : A →ₐ[k] AddMonoidAlgebra k M ⊗[k] A)
    (hco : (Algebra.TensorProduct.map (Bialgebra.comulAlgHom k (AddMonoidAlgebra k M))
        (AlgHom.id k A)).comp δ =
      ((Algebra.TensorProduct.assoc k k k (AddMonoidAlgebra k M) (AddMonoidAlgebra k M)
        A).symm.toAlgHom).comp
        ((Algebra.TensorProduct.map (AlgHom.id k (AddMonoidAlgebra k M)) δ).comp δ))
    (a : A) (ψ : M) : coeffs k M A (δ a) ψ ∈ piece δ ψ := by
  have h1 := coeffs_assoc_comul (δ a) ψ
  have h2 := coeffs_map_id δ (δ a) ψ
  have h3 : (Algebra.TensorProduct.map (Bialgebra.comulAlgHom k (AddMonoidAlgebra k M))
        (AlgHom.id k A)) (δ a) =
      (Algebra.TensorProduct.assoc k k k (AddMonoidAlgebra k M) (AddMonoidAlgebra k M)
        A).symm ((Algebra.TensorProduct.map (AlgHom.id k (AddMonoidAlgebra k M)) δ) (δ a)) :=
    DFunLike.congr_fun hco a
  rw [h3, AlgEquiv.apply_symm_apply, h2] at h1
  exact h1

private theorem sum_coeffs_delta (δ : A →ₐ[k] AddMonoidAlgebra k M ⊗[k] A)
    (hc : (Algebra.TensorProduct.map (Bialgebra.counitAlgHom k (AddMonoidAlgebra k M))
        (AlgHom.id k A)).comp δ = (Algebra.TensorProduct.lid k A).symm.toAlgHom) (a : A) :
    (coeffs k M A (δ a)).sum (fun _ b => b) = a := by
  rw [sum_coeffs]
  have : (Algebra.TensorProduct.map (Bialgebra.counitAlgHom k (AddMonoidAlgebra k M))
      (AlgHom.id k A)) (δ a) = (Algebra.TensorProduct.lid k A).symm a :=
    DFunLike.congr_fun hc a
  rw [this, AlgEquiv.apply_symm_apply]

private theorem coeffs_delta_of_mem {δ : A →ₐ[k] AddMonoidAlgebra k M ⊗[k] A} {χ : M} {a : A}
    (ha : a ∈ piece δ χ) : coeffs k M A (δ a) = Finsupp.single χ a := by
  rw [mem_piece.1 ha, coeffs_tmul_mono]

private theorem one_mem_piece (δ : A →ₐ[k] AddMonoidAlgebra k M ⊗[k] A) :
    (1 : A) ∈ piece δ 0 := by
  rw [mem_piece, map_one, Algebra.TensorProduct.one_def]
  rfl

private theorem mul_mem_piece (δ : A →ₐ[k] AddMonoidAlgebra k M ⊗[k] A) {i j : M} {a b : A}
    (ha : a ∈ piece δ i) (hb : b ∈ piece δ j) : a * b ∈ piece δ (i + j) := by
  rw [mem_piece] at *
  rw [map_mul, ha, hb, Algebra.TensorProduct.tmul_mul_tmul, AddMonoidAlgebra.single_mul_single]
  simp

private theorem isInternal_piece (δ : A →ₐ[k] AddMonoidAlgebra k M ⊗[k] A)
    (hc : (Algebra.TensorProduct.map (Bialgebra.counitAlgHom k (AddMonoidAlgebra k M))
        (AlgHom.id k A)).comp δ = (Algebra.TensorProduct.lid k A).symm.toAlgHom)
    (hco : (Algebra.TensorProduct.map (Bialgebra.comulAlgHom k (AddMonoidAlgebra k M))
        (AlgHom.id k A)).comp δ =
      ((Algebra.TensorProduct.assoc k k k (AddMonoidAlgebra k M) (AddMonoidAlgebra k M)
        A).symm.toAlgHom).comp
        ((Algebra.TensorProduct.map (AlgHom.id k (AddMonoidAlgebra k M)) δ).comp δ)) :
    DirectSum.IsInternal (piece δ) := by
  let toM : (DirectSum M fun χ => piece δ χ) →ₗ[k] (M →₀ A) :=
    DirectSum.toModule k M (M →₀ A) (fun χ => (Finsupp.lsingle χ) ∘ₗ (piece δ χ).subtype)
  have hA : ∀ f : DirectSum M fun χ => piece δ χ,
      coeffs k M A (δ (DirectSum.coeAddMonoidHom (piece δ) f)) = toM f := by
    intro f
    induction f using DirectSum.induction_on with
    | zero => simp
    | of χ x =>
      rw [DirectSum.coeAddMonoidHom_of, ← DirectSum.lof_eq_of k, DirectSum.toModule_lof]
      exact coeffs_delta_of_mem x.2
    | add x y hx hy =>
      rw [map_add, map_add, map_add, hx, hy]
      exact (map_add toM x y).symm
  have hB : ∀ (f : DirectSum M fun χ => piece δ χ) (χ : M), toM f χ = (f χ : A) := by
    intro f χ
    induction f using DirectSum.induction_on with
    | zero => simp
    | of ψ x =>
      rw [← DirectSum.lof_eq_of k, DirectSum.toModule_lof, DirectSum.lof_eq_of]
      by_cases h : ψ = χ
      · subst h
        simp
      · rw [DirectSum.of_eq_of_ne (β := fun χ => piece δ χ) ψ χ x (Ne.symm h)]
        simp [Finsupp.single_apply, h]
    | add x y hx hy => simp [hx, hy]
  refine ⟨?_, ?_⟩
  · rw [injective_iff_map_eq_zero]
    intro f hf
    have h0 : toM f = 0 := by rw [← hA, hf]; simp
    ext χ
    have := hB f χ
    rw [h0] at this
    simpa using this.symm
  · intro a
    refine ⟨∑ χ ∈ (coeffs k M A (δ a)).support, DirectSum.of (fun χ => piece δ χ) χ
      ⟨coeffs k M A (δ a) χ, coeffs_mem_piece δ hco a χ⟩, ?_⟩
    rw [map_sum]
    simp only [DirectSum.coeAddMonoidHom_of]
    exact sum_coeffs_delta δ hc a

private theorem delta_ext (δ δ' : A →ₐ[k] AddMonoidAlgebra k M ⊗[k] A)
    (hc : (Algebra.TensorProduct.map (Bialgebra.counitAlgHom k (AddMonoidAlgebra k M))
        (AlgHom.id k A)).comp δ = (Algebra.TensorProduct.lid k A).symm.toAlgHom)
    (hco : (Algebra.TensorProduct.map (Bialgebra.comulAlgHom k (AddMonoidAlgebra k M))
        (AlgHom.id k A)).comp δ =
      ((Algebra.TensorProduct.assoc k k k (AddMonoidAlgebra k M) (AddMonoidAlgebra k M)
        A).symm.toAlgHom).comp
        ((Algebra.TensorProduct.map (AlgHom.id k (AddMonoidAlgebra k M)) δ).comp δ))
    (h : ∀ χ, piece δ χ = piece δ' χ) : δ = δ' := by
  ext a
  have ha := sum_coeffs_delta δ hc a
  have hb := coeffs_mem_piece δ hco a
  have key : ∀ χ, δ (coeffs k M A (δ a) χ) = δ' (coeffs k M A (δ a) χ) := by
    intro χ
    have h1 : coeffs k M A (δ a) χ ∈ piece δ χ := hb χ
    have h2 : coeffs k M A (δ a) χ ∈ piece δ' χ := h χ ▸ h1
    rw [mem_piece.1 h1, mem_piece.1 h2]
  conv_lhs => rw [← ha]
  conv_rhs => rw [← ha]
  simp only [Finsupp.sum, map_sum, key]

private theorem exists_delta_of_grading (𝒜 : M → Submodule k A) (hi : DirectSum.IsInternal 𝒜)
    (hg : SetLike.GradedMonoid 𝒜) :
    ∃ δ : A →ₐ[k] AddMonoidAlgebra k M ⊗[k] A,
      (Algebra.TensorProduct.map (Bialgebra.counitAlgHom k (AddMonoidAlgebra k M))
        (AlgHom.id k A)).comp δ = (Algebra.TensorProduct.lid k A).symm.toAlgHom ∧
      (Algebra.TensorProduct.map (Bialgebra.comulAlgHom k (AddMonoidAlgebra k M))
        (AlgHom.id k A)).comp δ =
      ((Algebra.TensorProduct.assoc k k k (AddMonoidAlgebra k M) (AddMonoidAlgebra k M)
        A).symm.toAlgHom).comp
        ((Algebra.TensorProduct.map (AlgHom.id k (AddMonoidAlgebra k M)) δ).comp δ) ∧
      ∀ χ, piece δ χ = 𝒜 χ := by
  haveI : DirectSum.Decomposition 𝒜 := hi.chooseDecomposition
  let δlin : A →ₗ[k] AddMonoidAlgebra k M ⊗[k] A :=
    (DirectSum.toModule k M (AddMonoidAlgebra k M ⊗[k] A)
      (fun χ => (TensorProduct.mk k (AddMonoidAlgebra k M) A (mono k χ)) ∘ₗ
        (𝒜 χ).subtype)).comp
      (DirectSum.decomposeLinearEquiv 𝒜).toLinearMap
  have hδ : ∀ {χ : M} {a : A}, a ∈ 𝒜 χ → δlin a = mono k χ ⊗ₜ[k] a := by
    intro χ a ha
    simp only [δlin, LinearMap.comp_apply, LinearEquiv.coe_coe,
      DirectSum.decomposeLinearEquiv_apply]
    rw [DirectSum.decompose_of_mem 𝒜 ha, ← DirectSum.lof_eq_of k, DirectSum.toModule_lof]
    rfl
  have hone : δlin 1 = 1 := by
    rw [hδ hg.one_mem, Algebra.TensorProduct.one_def]
    rfl
  have hmul : ∀ x y : A, δlin (x * y) = δlin x * δlin y := by
    intro x y
    refine DirectSum.Decomposition.inductionOn 𝒜
      (motive := fun x => δlin (x * y) = δlin x * δlin y) ?_ ?_ ?_ x
    · simp
    · intro i m
      refine DirectSum.Decomposition.inductionOn 𝒜
        (motive := fun y => δlin (↑m * y) = δlin ↑m * δlin y) ?_ ?_ ?_ y
      · simp
      · intro j n
        rw [hδ (hg.mul_mem m.2 n.2), hδ m.2, hδ n.2, Algebra.TensorProduct.tmul_mul_tmul,
          AddMonoidAlgebra.single_mul_single]
        simp
      · intro n n' hn hn'
        rw [mul_add, map_add, map_add, mul_add, hn, hn']
    · intro m m' hm hm'
      rw [add_mul, map_add, map_add, add_mul, hm, hm']
  let δ : A →ₐ[k] AddMonoidAlgebra k M ⊗[k] A := AlgHom.ofLinearMap δlin hone hmul
  have hδ' : ∀ {χ : M} {a : A}, a ∈ 𝒜 χ → δ a = mono k χ ⊗ₜ[k] a := fun h => hδ h
  have hcomp : ∀ {χ : M} {a : A}, a ∈ 𝒜 χ → a ∈ piece δ χ := fun h => hδ' h
  refine ⟨δ, ?_, ?_, ?_⟩
  · ext a
    simp only [AlgHom.comp_apply, AlgEquiv.toAlgHom_eq_coe, AlgHom.coe_coe]
    refine DirectSum.Decomposition.inductionOn 𝒜
      (motive := fun a => (Algebra.TensorProduct.map
        (Bialgebra.counitAlgHom k (AddMonoidAlgebra k M)) (AlgHom.id k A)) (δ a) =
        (Algebra.TensorProduct.lid k A).symm a) ?_ ?_ ?_ a
    · simp
    · intro i m
      rw [hδ' m.2]
      simp
    · intro m m' hm hm'
      rw [map_add, map_add, map_add, hm, hm']
  · ext a
    simp only [AlgHom.comp_apply, AlgEquiv.toAlgHom_eq_coe, AlgHom.coe_coe]
    refine DirectSum.Decomposition.inductionOn 𝒜
      (motive := fun a => (Algebra.TensorProduct.map
        (Bialgebra.comulAlgHom k (AddMonoidAlgebra k M)) (AlgHom.id k A)) (δ a) =
        (Algebra.TensorProduct.assoc k k k (AddMonoidAlgebra k M) (AddMonoidAlgebra k M)
          A).symm ((Algebra.TensorProduct.map (AlgHom.id k (AddMonoidAlgebra k M)) δ)
            (δ a))) ?_ ?_ ?_ a
    · simp
    · intro i m
      rw [hδ' m.2, Algebra.TensorProduct.map_tmul, Algebra.TensorProduct.map_tmul, hδ' m.2,
        AlgHom.id_apply, AlgHom.id_apply, Algebra.TensorProduct.assoc_symm_tmul]
      have := comul_single_eq (k := k) i 1
      rw [this]
    · intro m m' hm hm'
      simp only [map_add, hm, hm']
  · intro χ
    classical
    refine le_antisymm ?_ (fun a ha => hcomp ha)
    intro a ha
    have hsum := DirectSum.sum_support_decompose 𝒜 a
    have h1 : coeffs k M A (δ a) = Finsupp.single χ a := coeffs_delta_of_mem ha
    have h2 : coeffs k M A (δ a) = ∑ ψ ∈ DFinsupp.support (DirectSum.decompose 𝒜 a),
        Finsupp.single ψ (DirectSum.decompose 𝒜 a ψ : A) := by
      conv_lhs => rw [← hsum]
      rw [map_sum, map_sum]
      refine Finset.sum_congr rfl fun ψ _ => ?_
      exact coeffs_delta_of_mem (hcomp (DirectSum.decompose 𝒜 a ψ).2)
    have h3 := congrArg (fun f => f χ) (h1.symm.trans h2)
    simp only [Finsupp.single_eq_same, Finsupp.finset_sum_apply, Finsupp.single_apply] at h3
    rw [Finset.sum_ite_eq'] at h3
    split_ifs at h3 with h
    · rw [h3]
      exact (DirectSum.decompose 𝒜 a χ).2
    · rw [h3]
      exact zero_mem _

end alg

section W

open TensorProduct

variable {k : Type u} [Field k] {M : Type u} [AddCommMonoid M] [DecidableEq M]
  (A : Type u) [CommRing A] [Algebra k A]

private theorem mem_homogeneousSections_iff (χ : M)
    (act : ModObj ((Spec (.of (AddMonoidAlgebra k M))).asOver (Spec (.of k)))
      ((Spec (.of A)).asOver (Spec (.of k))))
    (x : Γ(((Spec (.of A)).asOver (Spec (.of k))).left, ⊤)) :
    x ∈ @homogeneousSections k _ M _ χ ((Spec (.of A)).asOver (Spec (.of k))) act ⊤ ↔
      (modObjEquivCoactionSpec (R := .of k) (AddMonoidAlgebra k M) A act).δ
        ((Scheme.ΓSpecIso (.of A)).hom x) =
        AddMonoidAlgebra.single χ (1 : k) ⊗ₜ[k] (Scheme.ΓSpecIso (.of A)).hom x := by
  let B := AddMonoidAlgebra k M
  have hsm := smul_left (R := .of k) B A act
  have hfst : (fst ((Spec (.of B)).asOver (Spec (.of k)))
        ((Spec (.of A)).asOver (Spec (.of k)))).left =
      (pullbackSpecIso k B A).hom ≫
        Spec.map (CommRingCat.ofHom
          (Algebra.TensorProduct.includeLeftRingHom : B →+* B ⊗[k] A)) := by
    rw [Over.fst_left]
    show Limits.pullback.fst (Spec.map (CommRingCat.ofHom (algebraMap k B)))
      (Spec.map (CommRingCat.ofHom (algebraMap k A))) = _
    rw [← pullbackSpecIso_inv_fst, Iso.hom_inv_id_assoc]
  have hsnd : (snd ((Spec (.of B)).asOver (Spec (.of k)))
        ((Spec (.of A)).asOver (Spec (.of k)))).left =
      (pullbackSpecIso k B A).hom ≫
        Spec.map (CommRingCat.ofHom
          ((Algebra.TensorProduct.includeRight : A →ₐ[k] B ⊗[k] A) : A →+* B ⊗[k] A)) := by
    rw [Over.snd_left]
    show Limits.pullback.snd (Spec.map (CommRingCat.ofHom (algebraMap k B)))
      (Spec.map (CommRingCat.ofHom (algebraMap k A))) = _
    rw [← pullbackSpecIso_inv_snd, Iso.hom_inv_id_assoc]
  refine (mem_aux _ _ _ x).trans ?_
  refine (mem_aux2 (pullbackSpecIso k B A) _ _ _ _ _ _ hsm hsnd hfst x
    (AddMonoidAlgebra.of' k M χ)).trans ?_
  have key : ∀ y : A, (ConcreteCategory.hom (CommRingCat.ofHom
      (Algebra.TensorProduct.includeLeftRingHom : B →+* B ⊗[k] A))) (AddMonoidAlgebra.of' k M χ) *
      (ConcreteCategory.hom (CommRingCat.ofHom
        ((Algebra.TensorProduct.includeRight : A →ₐ[k] B ⊗[k] A) : A →+* B ⊗[k] A))) y =
      AddMonoidAlgebra.single χ (1 : k) ⊗ₜ[k] y := by
    intro y
    show (AddMonoidAlgebra.single χ (1 : k) ⊗ₜ[k] (1 : A)) * ((1 : B) ⊗ₜ[k] y) = _
    rw [Algebra.TensorProduct.tmul_mul_tmul]
    simp
  rw [key]
  rfl

end W

/-- For a commutative `k`-algebra `A` and a commutative monoid `M`, sending an action of
`Spec k[M]` on `Spec A` to its family of graded pieces `(A_χ)_{χ ∈ M}` is a bijection onto the
`M`-gradings of `A`: it is injective, and its image consists of the families of `k`-subspaces
with `A = ⨁_χ A_χ` and `A_χ A_ψ ⊆ A_{χ + ψ}`. -/
@[mmp "lem_tzn1_qt_grading_decomposition"]
public theorem homogeneousSections_injective_and_range_eq {k : Type u} [Field k] {M : Type u}
    [AddCommMonoid M] [DecidableEq M] (A : Type u) [CommRing A] [Algebra k A] :
    let X := (Spec (.of A)).asOver (Spec (.of k))
    let G := (Spec (.of (AddMonoidAlgebra k M))).asOver (Spec (.of k))
    let pieces : ModObj G X → M → AddSubgroup A := fun act χ ↦
      (@homogeneousSections k _ M _ χ X act ⊤).map
        (Scheme.ΓSpecIso (.of A)).hom.hom.toAddMonoidHom
    Function.Injective pieces ∧
      Set.range pieces = {𝒢 | ∃ 𝒜 : M → Submodule k A, (∀ χ, (𝒜 χ).toAddSubgroup = 𝒢 χ) ∧
        DirectSum.IsInternal 𝒜 ∧ SetLike.GradedMonoid 𝒜} := by
  intro X G pieces
  let E := modObjEquivCoactionSpec (R := .of k) (AddMonoidAlgebra k M) A
  have hpieces : ∀ (act : ModObj G X) (χ : M),
      pieces act χ = (piece (E act).δ χ).toAddSubgroup := by
    intro act χ
    ext a
    constructor
    · rintro ⟨x, hx, rfl⟩
      exact (mem_homogeneousSections_iff A χ act x).1 hx
    · intro ha
      refine ⟨(Scheme.ΓSpecIso (.of A)).inv a, ?_, by simp⟩
      refine (mem_homogeneousSections_iff A χ act _).2 ?_
      have h : (Scheme.ΓSpecIso (.of A)).hom ((Scheme.ΓSpecIso (.of A)).inv a) = a := by simp
      rw [h]
      exact ha
  refine ⟨?_, ?_⟩
  · intro act act' h
    apply E.injective
    exact Coaction.ext (delta_ext _ _ (E act).counit (E act).coassoc fun χ =>
      Submodule.toAddSubgroup_injective ((hpieces act χ).symm.trans
        ((congrFun h χ).trans (hpieces act' χ))))
  · ext 𝒢
    constructor
    · rintro ⟨act, rfl⟩
      exact ⟨piece (E act).δ, fun χ => (hpieces act χ).symm,
        isInternal_piece _ (E act).counit (E act).coassoc,
        { one_mem := one_mem_piece _
          mul_mem := fun _ _ _ _ hi hj => mul_mem_piece _ hi hj }⟩
    · rintro ⟨𝒜, h𝒜, hi, hg⟩
      obtain ⟨δ, hc, hco, hp⟩ := exists_delta_of_grading 𝒜 hi hg
      refine ⟨E.symm ⟨δ, hc, hco⟩, ?_⟩
      funext χ
      rw [hpieces, Equiv.apply_symm_apply]
      show (piece δ χ).toAddSubgroup = 𝒢 χ
      rw [hp, h𝒜]

end MMP

end
