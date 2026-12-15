module
public import Mathlib
public import MMP.Attr
public import MMP.AlgebraicGeometry.Toroidal.QuotientTower.InvariantAlgebra
public import MMP.AlgebraicGeometry.Toroidal.CobordantBlowup.Sequence.Defs
public import MMP.AlgebraicGeometry.Toroidal.QuotientTower.QuotientStepGlue
public import MMP.AlgebraicGeometry.Toroidal.QuotientTower.QuotientStepGood
public import MMP.AlgebraicGeometry.Toroidal.QuotientTower.InvariantAlgebraFG
public import MMP.AlgebraicGeometry.ProjectiveSpectrum.RelativeProjProjective
public import MMP.AlgebraicGeometry.Toroidal.LogSmooth.Normal
public import MMP.AlgebraicGeometry.GoodQuotient.TransferAlongGroupIso
import all MMP.AlgebraicGeometry.Toroidal.Action.StableSubmanifoldSimple

/-!
# The good quotient of a cobordant blow-up as a relative `Proj`

Let `k` be an algebraically closed field of characteristic zero, let `B` be a scheme over `k` with
a simple normal crossings divisor `D_B`, and let `(W_{i+1}, T_{i+1}) → (W_i, T_i) → ⋯ → (W_0, 1)`
be a cobordant sequence on a log smooth `B`-scheme `W_0` of finite type over `k`, with tori `T_j`,
whose last step `σ : W_{i+1} → W_i` is the cobordant blow-up of `W_i` along the toroidal centre
`J = K^{1/d}`, for an ideal sheaf `K` on `W_i` and a natural number `d`, with exceptional
coordinate `s` and `u = s⁻¹`. Let `π_i : W_i → Y_i` be a good quotient by `T_i` with `Y_i`
quasi-compact. Let `𝒜` be the graded algebra of invariants: a quasi-coherent `ℕ`-graded
`𝒪_{Y_i}`-algebra with `𝒜_0 = 𝒪_{Y_i}`, whose sections over an affine open `V ⊆ Y_i`, with
`π_i⁻¹(V) = Spec R`, are `𝒜(V) = ⨁_{e ≥ 0} J_e(R)_0 u^e`, compatibly with restriction, where
`J_e(R) ⊆ R` is the ideal of sections of weight `e` of `J` and `J_e(R)_0` is its `T_i`-invariant
part. Let `τ : Y_{i+1} = Proj_{Y_i} 𝒜 → Y_i` be its relative `Proj`. Then there is a good quotient
`π_{i+1} : W_{i+1} → Y_{i+1}` by `T_{i+1}` with `τ ∘ π_{i+1} = π_i ∘ σ`, and `τ` is projective.
Moreover, for every affine open `V ⊆ Y_i` and every `h ∈ 𝒜_E(V)` with `E > 0`,
`π_{i+1}⁻¹(D_+(h)) = D(h)`, where `D_+(h) ⊆ Y_{i+1}` is the basic open chart of `h` and
`D(h) ⊆ σ⁻¹(π_i⁻¹(V))` is the non-vanishing locus of the function `h u^E`.

## Main results

* `IsGoodQuotient.exists_isGoodQuotient_relativeProj`: the relative `Proj` of the graded algebra
  of invariants is a good quotient of the cobordant blow-up, compatible with `σ` and with the
  basic open charts `D_+(h)`, and is projective over `Y_i`.

## Implementation notes

* [Włodarczyk] works over `ℂ`; here `k` is any algebraically closed field of characteristic
  zero. The cobordant sequence is given as one ending at `W_i` together with the data of its
  last step `σ`, as in the constructor `CobordantSequence.snoc`. [Włodarczyk] also assumes that
  `W_{i+1}` and the lifted action are log smooth and that `K` itself is `T_i`-stable; these
  hypotheses are not needed and are omitted.
* That `W_0` is of finite type over `k` is expressed by `LocallyOfFiniteType` and `QuasiCompact`
  of `W_0 → Spec k`. [Włodarczyk] assumes `Y_i` of finite type over `k`, but only the
  quasi-compactness of `Y_i` is used (projectivity of a relative `Proj`,
  `isGrothendieckProjective_relativeProjToBase`), so the hypothesis is `CompactSpace Y_i`.
* As in `IsGoodQuotient.exists_gradedAlgebra_of_isCobordantBlowup`, the torus `T_i` acts on `W_i`
  through an isomorphism of monoid objects `φ : Spec k[M] ≅ T_i`, and the graded algebra `𝒜` is
  given with its identification `ι` of `𝒜_e(V)` with `J_e(R)_0 ⊆ R` over the affine opens `V` of
  `Y_i`, which determines `𝒜` up to isomorphism.
  The relative `Proj` is `Stacks.RelativeProj.Situation.relativeProj` of the situation given by
  `Y_i` and `𝒜`, with `τ = Stacks.RelativeProj.Situation.relativeProjToBase`.
* The quotient `π_{i+1}` is a good quotient for every presentation `φ' : Spec k[M'] ≅ T_{i+1}` of
  the torus `T_{i+1} = T_i × 𝔾ₘ` (for instance `M' = M × ℤ`), the action of `Spec k[M']` on
  `W_{i+1}` being that of `T_{i+1}` through `φ'`.
* For `h ∈ 𝒜_E(V)` the chart `D_+(h) ⊆ Proj_{Y_i} 𝒜` is the image of the basic open
  `D_+(h) ⊆ Proj 𝒜(V)` under the open immersion `Stacks.RelativeProj.Situation.relativeProjChart`.
  The open `D(h) ⊆ W_{i+1}` is the non-vanishing locus of the section `y = (ι h) u^E` of
  `σ⁻¹(π_i⁻¹ V)`, the section with `y s^E = σ^*(ι h)`.
* The character monoid `M` of the given presentation of `T_i` is only a commutative monoid in the
  statement. Since `T_i = 𝔾ₘⁱ` is the iterated product of `Spec k[ℤ]`, the torus is also
  `Spec k[M']` for the free abelian group `M' = ℤⁱ` (as an isomorphism of monoid schemes), and
  good quotients and invariant sections are unchanged when the action is transported along an
  isomorphism of tori; the construction of `π_{i+1}` is carried out for `M'`.
* Finite generation of the algebra of invariants needs that `W_i` is reduced; this holds since
  a log smooth `B`-scheme is normal.

## References

* [J. Włodarczyk, *Cobordant blow-ups*][Włodarczyk], arXiv:2203.03090
-/

open CategoryTheory MonoidalCategory CartesianMonoidalCategory AlgebraicGeometry LaurentPolynomial
  Opposite Limits

universe u

namespace MMP

section Torus

open scoped TensorProduct MonObj

variable {R : CommRingCat.{u}}

/-- The monoid object `Spec R[A]` of `(CommAlgCat R)ᵒᵖ`. -/
private noncomputable abbrev GmOp (A : Type u) [AddCommMonoid A] : Mon (CommAlgCat R)ᵒᵖ :=
  (commBialgCatEquivComonCommAlgCat R).functor.leftOp.obj
    (op (CommBialgCat.of R (AddMonoidAlgebra R A)))

private noncomputable def GmOp.map {A A' : Type u} [AddCommMonoid A] [AddCommMonoid A']
    (φ : A →+ A') : (GmOp (R := R) A').X ⟶ (GmOp (R := R) A).X :=
  (CommAlgCat.ofHom (AddMonoidAlgebra.mapDomainAlgHom R R φ)).op

private instance GmOp.isMonHom_map {A A' : Type u} [AddCommMonoid A] [AddCommMonoid A']
    (φ : A →+ A') : IsMonHom (GmOp.map (R := R) φ) := by
  constructor
  · apply Quiver.Hom.unop_inj
    apply CommAlgCat.hom_ext
    apply AddMonoidAlgebra.algHom_ext
    · intro a
      show (Bialgebra.counitAlgHom R (AddMonoidAlgebra R A'))
        (AddMonoidAlgebra.mapDomain φ (AddMonoidAlgebra.single a 1)) =
        (Bialgebra.counitAlgHom R (AddMonoidAlgebra R A)) (AddMonoidAlgebra.single a 1)
      simp [AddMonoidAlgebra.mapDomain_single]
    · exact Subsingleton.elim _ _
  · apply Quiver.Hom.unop_inj
    apply CommAlgCat.hom_ext
    apply AddMonoidAlgebra.algHom_ext
    · intro a
      show (Bialgebra.comulAlgHom R (AddMonoidAlgebra R A'))
        (AddMonoidAlgebra.mapDomain φ (AddMonoidAlgebra.single a 1)) =
        (Algebra.TensorProduct.map (AddMonoidAlgebra.mapDomainAlgHom R R φ)
          (AddMonoidAlgebra.mapDomainAlgHom R R φ))
        ((Bialgebra.comulAlgHom R (AddMonoidAlgebra R A)) (AddMonoidAlgebra.single a 1))
      simp [AddMonoidAlgebra.mapDomain_single]
    · exact Subsingleton.elim _ _

private noncomputable def prodAlg (A B : Type u) [AddCommMonoid A] [AddCommMonoid B] :
    (AddMonoidAlgebra R A) ⊗[R] (AddMonoidAlgebra R B) ≃ₐ[R] AddMonoidAlgebra R (A × B) :=
  AlgEquiv.ofAlgHom
    (Algebra.TensorProduct.lift
      (AddMonoidAlgebra.mapDomainAlgHom R R (AddMonoidHom.inl A B))
      (AddMonoidAlgebra.mapDomainAlgHom R R (AddMonoidHom.inr A B))
      (fun _ _ => Commute.all _ _))
    (AddMonoidAlgebra.lift R ((AddMonoidAlgebra R A) ⊗[R] (AddMonoidAlgebra R B)) (A × B)
      { toFun := fun p => AddMonoidAlgebra.single p.toAdd.1 (1 : R) ⊗ₜ[R]
          AddMonoidAlgebra.single p.toAdd.2 (1 : R)
        map_one' := by
          simp only [toAdd_one, Prod.fst_zero, Prod.snd_zero]
          rfl
        map_mul' := fun p q => by
          simp only [toAdd_mul, Prod.fst_add, Prod.snd_add, Algebra.TensorProduct.tmul_mul_tmul]
          simp [AddMonoidAlgebra.single_mul_single] })
    (by
      apply AddMonoidAlgebra.algHom_ext
      · intro p
        simp [AddMonoidAlgebra.lift_single, AddMonoidAlgebra.mapDomain_single]
      · exact Subsingleton.elim _ _)
    (by
      apply Algebra.TensorProduct.ext
      · apply AddMonoidAlgebra.algHom_ext
        · intro a
          simp [AddMonoidAlgebra.lift_single, AddMonoidAlgebra.mapDomain_single]
          rfl
        · exact Subsingleton.elim _ _
      · apply AddMonoidAlgebra.algHom_ext
        · intro a
          simp [AddMonoidAlgebra.lift_single, AddMonoidAlgebra.mapDomain_single]
          rfl
        · exact Subsingleton.elim _ _)

private noncomputable def prodE (A B : Type u) [AddCommMonoid A] [AddCommMonoid B] :
    (GmOp (R := R) (A × B)).X ≅ (GmOp (R := R) A ⊗ GmOp (R := R) B).X :=
  (CommAlgCat.isoMk (prodAlg (R := R) A B)).op

private theorem prodE_hom (A B : Type u) [AddCommMonoid A] [AddCommMonoid B] :
    (prodE (R := R) A B).hom = lift (GmOp.map (R := R) (AddMonoidHom.inl A B))
      (GmOp.map (R := R) (AddMonoidHom.inr A B)) := by
  apply Quiver.Hom.unop_inj
  apply CommAlgCat.hom_ext
  rfl

private instance prodE_isMonHom (A B : Type u) [AddCommMonoid A] [AddCommMonoid B] :
    IsMonHom (prodE (R := R) A B).hom := by
  rw [prodE_hom]
  infer_instance

/-- The monoid scheme of a product of monoids is the product of the monoid schemes. -/
private noncomputable def monProdIso (A B : Type u) [AddCommMonoid A] [AddCommMonoid B] :
    Mon.mk ((Spec (.of (AddMonoidAlgebra R (A × B)))).asOver (Spec R)) ≅
      Mon.mk ((Spec (.of (AddMonoidAlgebra R A))).asOver (Spec R)) ⊗
        Mon.mk ((Spec (.of (AddMonoidAlgebra R B))).asOver (Spec R)) :=
  ((algSpec R).mapMon.mapIso (Mon.mkIso' (prodE (R := R) A B))) ≪≫
    (Functor.Monoidal.μIso (algSpec R).mapMon (GmOp (R := R) A) (GmOp (R := R) B)).symm

private noncomputable def unitAlg : AddMonoidAlgebra R PUnit.{u + 1} ≃ₐ[R] R :=
  AlgEquiv.ofAlgHom (Bialgebra.counitAlgHom R (AddMonoidAlgebra R PUnit.{u + 1}))
    AddMonoidAlgebra.singleZeroAlgHom (Subsingleton.elim _ _)
    (by
      apply AddMonoidAlgebra.algHom_ext
      · intro m
        obtain rfl : m = 0 := Subsingleton.elim _ _
        simp
      · exact Subsingleton.elim _ _)

private noncomputable def unitE : 𝟙_ (CommAlgCat R)ᵒᵖ ≅ (GmOp (R := R) PUnit.{u + 1}).X :=
  (CommAlgCat.isoMk (unitAlg (R := R))).op

private theorem unitE_hom : (unitE (R := R)).hom = η[(GmOp (R := R) PUnit.{u + 1}).X] := rfl

private theorem isMonHom_unitE : IsMonHom (unitE (R := R)).hom := by
  have h1 : IsMonHom (default : Mon.trivial (CommAlgCat R)ᵒᵖ ⟶ GmOp (R := R) PUnit.{u + 1}).hom :=
    inferInstance
  rw [Mon.uniqueHomFromTrivial_default_hom] at h1
  rw [unitE_hom]
  exact h1

private noncomputable def monUnitIso :
    𝟙_ (Mon (CommAlgCat R)ᵒᵖ) ≅ GmOp (R := R) PUnit.{u + 1} :=
  @Mon.mkIso' _ _ _ _ _ _ _ (unitE (R := R)) isMonHom_unitE

/-- The monoid scheme of the trivial monoid is the unit. -/
private noncomputable def monUnitIso' :
    Mon.mk ((Spec (.of (AddMonoidAlgebra R PUnit.{u + 1}))).asOver (Spec R)) ≅
      𝟙_ (Mon (Over (Spec R))) :=
  ((algSpec R).mapMon.mapIso (monUnitIso (R := R)).symm) ≪≫
    (Functor.Monoidal.εIso (algSpec R).mapMon).symm

/-- The monoid scheme `Spec R[ℤ]` is `Spec R[ULift ℤ]`. -/
private noncomputable def monUliftIso :
    Mon.mk ((Spec (.of (AddMonoidAlgebra R ℤ))).asOver (Spec R)) ≅
      Mon.mk ((Spec (.of (AddMonoidAlgebra R (ULift.{u} ℤ)))).asOver (Spec R)) :=
  (bialgSpec R).mapIso
    (CommBialgCat.isoMk (AddMonoidAlgebra.domCongrBialgEquiv R R (AddEquiv.ulift : ULift.{u} ℤ ≃+ ℤ))).op

end Torus

/-- The torus `T_n = 𝔾ₘⁿ` is `Spec k[M']` for a free abelian group `M'` of finite rank. -/
private theorem exists_free_presentation (k : Type u) [Field k] (n : ℕ) :
    ∃ (M' : Type u) (_ : AddCommGroup M') (_ : Module.Free ℤ M') (_ : Module.Finite ℤ M'),
      Nonempty (Mon.mk ((Spec (.of (AddMonoidAlgebra k M'))).asOver (Spec (.of k))) ≅
        Nat.rec (motive := fun _ ↦ Mon (Over (Spec (.of k)))) (𝟙_ _)
          (fun _ G ↦ G ⊗ Mon.mk ((Spec (.of k[T;T⁻¹])).asOver (Spec (.of k)))) n) := by
  induction n with
  | zero =>
    exact ⟨PUnit.{u + 1}, inferInstance, inferInstance, inferInstance,
      ⟨monUnitIso' (R := CommRingCat.of k)⟩⟩
  | succ n ih =>
    obtain ⟨M', _, _, _, ⟨e⟩⟩ := ih
    exact ⟨M' × ULift.{u} ℤ, inferInstance, inferInstance, inferInstance,
      ⟨monProdIso (R := CommRingCat.of k) M' (ULift.{u} ℤ) ≪≫
        tensorIso e (monUliftIso (R := CommRingCat.of k)).symm⟩⟩

/-- Let `S` be a cobordant sequence on the log smooth `B`-scheme `(W, D_W, f)`, `W` of finite
type over `k`, ending at `W_i = X`, and let `σ : X' ⟶ X` be a further cobordant blow-up along the
toroidal centre `K^{1/d}`, with exceptional coordinate `s` and lifted action `act'` of `T_{i+1}`.
Let `π : X ⟶ Y` be a good quotient by `T_i`
(acting through `φ : Spec k[M] ≅ T_i`) with `Y` quasi-compact, and let `𝒜` be the graded algebra
of invariants, identified over every affine open `V ⊆ Y` with `⨁_{e ≥ 0} J_e(π⁻¹ V)_0 u^e` by `ι`.
Then there is a good quotient `π' : X' ⟶ Proj_Y 𝒜` by `T_{i+1}` with `π' ≫ τ = σ ≫ π`, such that
`π'⁻¹(D_+(h)) = D(h)` for all affine `V ⊆ Y` and `h ∈ 𝒜_E(V)`, `E > 0`; and `τ : Proj_Y 𝒜 ⟶ Y`
is projective. -/
@[mmp "lem_tzn1_qt_tower_quotient_step"]
public theorem IsGoodQuotient.exists_isGoodQuotient_relativeProj {k : Type u} [Field k]
    [IsAlgClosed k] [CharZero k] {B W : Scheme.{u}} {sB : B ⟶ Spec (.of k)}
    {DB : Mori.Divisor B} {f : W ⟶ B} {DW : W.IdealSheafData} (hB : IsSNCBase sB DB)
    [LocallyOfFiniteType (f ≫ sB)] [QuasiCompact (f ≫ sB)]
    {n : ℕ} {X : Scheme.{u}} {fX : X ⟶ B} {DX : X.IdealSheafData}
    {act : ModObj (Nat.rec (motive := fun _ ↦ Mon (Over (Spec (.of k)))) (𝟙_ _)
      (fun _ G ↦ G ⊗ Mon.mk ((Spec (.of k[T;T⁻¹])).asOver (Spec (.of k)))) n).X
      (Over.mk (fX ≫ sB))}
    {s₀ : Fin n → Γ(X, ⊤)} (S : CobordantSequence sB DB f DW n X fX DX act s₀)
    (K : X.IdealSheafData) (d : ℕ) (hK : IsToroidalCentre sB DB fX DX K d)
    (comap_weightedSectionIdeal : ∀ e : ℤ,
      (weightedSectionIdeal K d e).comap act.smul.left =
        (weightedSectionIdeal K d e).comap (snd _ (Over.mk (fX ≫ sB))).left)
    {X' : Scheme.{u}} (σ : X' ⟶ X) (s : Γ(X', ⊤))
    (act' : ModObj (Nat.rec (motive := fun _ ↦ Mon (Over (Spec (.of k)))) (𝟙_ _)
      (fun _ G ↦ G ⊗ Mon.mk ((Spec (.of k[T;T⁻¹])).asOver (Spec (.of k)))) (n + 1)).X
      (Over.mk ((σ ≫ fX) ≫ sB)))
    (isCobordantBlowup : ∃ _ : ModObj ((Spec (.of k[T;T⁻¹])).asOver (Spec (.of k)))
        (Over.mk (σ ≫ fX ≫ sB)),
      ModObj.smul (M := (Spec (.of k[T;T⁻¹])).asOver (Spec (.of k)))
          (X := Over.mk (σ ≫ fX ≫ sB)) =
        (lift (toUnit _ ≫ MonObj.one) (𝟙 _) ▷ _) ≫ act'.smul ∧
      IsCobordantBlowup (fX ≫ sB) K d σ s)
    (smul_comp_σ : act'.smul.left ≫ σ =
      ((fst _ ((Spec (.of k[T;T⁻¹])).asOver (Spec (.of k))) ⊗ₘ Over.homMk σ) ≫
        act.smul).left)
    (smul_s : act'.smul.left.appTop s =
      (fst _ _ ≫ snd _ ((Spec (.of k[T;T⁻¹])).asOver (Spec (.of k)))).left.appTop
          ((Scheme.ΓSpecIso (.of k[T;T⁻¹])).inv (T (-1))) *
        (snd _ (Over.mk ((σ ≫ fX) ≫ sB))).left.appTop s)
    (M : Type u) [AddCommMonoid M]
    (φ : Mon.mk ((Spec (.of (AddMonoidAlgebra k M))).asOver (Spec (.of k))) ≅
      Nat.rec (motive := fun _ ↦ Mon (Over (Spec (.of k)))) (𝟙_ _)
        (fun _ G ↦ G ⊗ Mon.mk ((Spec (.of k[T;T⁻¹])).asOver (Spec (.of k)))) n)
    [actM : ModObj ((Spec (.of (AddMonoidAlgebra k M))).asOver (Spec (.of k)))
      (Over.mk (fX ≫ sB))]
    (hφ : actM.smul = (φ.hom.hom ▷ Over.mk (fX ≫ sB)) ≫ act.smul)
    {Y : Scheme.{u}} [CompactSpace Y] {π : X ⟶ Y}
    (hπ : IsGoodQuotient (X := Over.mk (fX ≫ sB)) M π)
    (𝒜 : SheafOfModules.GradedAlgebra.{u, u, u, u} Y.ringCatSheaf)
    (h₁ : ∀ (i j : ℤ) (V : Y.Opensᵒᵖ) (a : (𝒜.piece i).val.obj V)
      (b : (𝒜.piece j).val.obj V), (𝒜.mul i j).app V a b ≍ (𝒜.mul j i).app V b a)
    (h₂ : ∀ n < 0, IsZero (𝒜.piece n))
    (h₃ : ∀ n, (𝒜.piece n).IsQuasicoherent)
    (h₀ : ∀ V : Y.Opens, Function.Bijective
      (fun r : Y.ringCatSheaf.obj.obj (op V) ↦ r • 𝒜.one.eval (op V)))
    (ι : ∀ (V : Y.Opens) (e : ℤ), (𝒜.piece e).val.obj (op V) → Γ(X, π ⁻¹ᵁ V))
    (hι : ∀ (V : Y.Opens) (_ : IsAffineOpen V) (hO : IsAffineOpen (π ⁻¹ᵁ V)),
      let U : X.affineOpens := ⟨π ⁻¹ᵁ V, hO⟩
      let J : ℤ → Ideal Γ(X, U) := fun e ↦ (weightedSectionIdeal K d e).ideal U
      let R : M → AddSubgroup Γ(X, U) := fun χ ↦ homogeneousSections χ (Over.mk (fX ≫ sB)) U.1
      (∀ e : ℤ, Function.Injective (ι V e)) ∧
      (∀ e : ℕ, Set.range (ι V e) = (J e : Set Γ(X, U)) ∩ (R 0 : Set Γ(X, U))) ∧
      (∀ (e : ℤ) (x y : (𝒜.piece e).val.obj (op V)), ι V e (x + y) = ι V e x + ι V e y) ∧
      (∀ (e : ℤ) (r : Y.ringCatSheaf.obj.obj (op V)) (x : (𝒜.piece e).val.obj (op V)),
        ι V e (r • x) = π.app V r * ι V e x) ∧
      (∀ (i j : ℤ) (x : (𝒜.piece i).val.obj (op V)) (y : (𝒜.piece j).val.obj (op V)),
        ι V (i + j) ((𝒜.mul i j).app (op V) x y) = ι V i x * ι V j y) ∧
      ι V 0 (𝒜.one.eval (op V)) = 1 ∧
      (∀ (V' : Y.Opens) (_ : IsAffineOpen V') (h : V' ≤ V) (e : ℤ)
        (x : (𝒜.piece e).val.obj (op V)),
        ι V' e ((𝒜.piece e).val.map (homOfLE h).op x) =
          X.presheaf.map (homOfLE (Scheme.Hom.preimage_mono π h)).op (ι V e x))) :
    let 𝒮 : Stacks.RelativeProj.Situation.{u} := ⟨Y, 𝒜, h₁, h₂, h₃⟩
    ∃ π' : X' ⟶ 𝒮.relativeProj,
      -- `π'` is a good quotient by `T_{i+1}`, for every presentation `Spec k[M'] ≅ T_{i+1}`
      (∀ (M' : Type u) [AddCommMonoid M']
        (φ' : Mon.mk ((Spec (.of (AddMonoidAlgebra k M'))).asOver (Spec (.of k))) ≅
          Nat.rec (motive := fun _ ↦ Mon (Over (Spec (.of k)))) (𝟙_ _)
            (fun _ G ↦ G ⊗ Mon.mk ((Spec (.of k[T;T⁻¹])).asOver (Spec (.of k)))) (n + 1))
        [actM' : ModObj ((Spec (.of (AddMonoidAlgebra k M'))).asOver (Spec (.of k)))
          (Over.mk ((σ ≫ fX) ≫ sB))],
        actM'.smul = (φ'.hom.hom ▷ Over.mk ((σ ≫ fX) ≫ sB)) ≫ act'.smul →
        IsGoodQuotient (X := Over.mk ((σ ≫ fX) ≫ sB)) M' π') ∧
      -- `τ ∘ π_{i+1} = π_i ∘ σ`
      π' ≫ 𝒮.relativeProjToBase = σ ≫ π ∧
      -- `π_{i+1}⁻¹(D_+(h)) = D(h)` for `h ∈ 𝒜_E(V)`, `E > 0`, where `D(h)` is the
      -- non-vanishing locus of the section `y = (ι h) u^E` of `σ⁻¹(π⁻¹ V)`
      (∀ (V : Y.affineOpens) (E : ℕ), 0 < E →
        ∀ (h : (𝒜.piece E).val.obj (op V.1)) (y : Γ(X', σ ⁻¹ᵁ π ⁻¹ᵁ V.1)),
          y * X'.presheaf.map (homOfLE le_top).op s ^ E = σ.app (π ⁻¹ᵁ V.1) (ι V.1 E h) →
          π' ⁻¹ᵁ (𝒮.relativeProjChart V ''ᵁ
              Proj.basicOpen (𝒮.sectionRingGrading V.1)
                (DirectSum.of (𝒮.sectionPieces V.1) E h)) =
            X'.basicOpen y) ∧
      -- `τ` is projective
      IsGrothendieckProjective 𝒮.relativeProjToBase := by
  intro 𝒮
  haveI hlft : LocallyOfFiniteType (fX ≫ sB) :=
    locallyOfFiniteType_of_logSmooth_sm (isLogSmoothOver_of_seq S)
  haveI hnorm : IsNormal X := (isLogSmoothOver_of_seq S).isNormal
  haveI hred : IsReduced X := inferInstance
  obtain ⟨M', _, _, _, ⟨φ'⟩⟩ := exists_free_presentation k n
  letI actM' : ModObj ((Spec (.of (AddMonoidAlgebra k M'))).asOver (Spec (.of k)))
      (Over.mk (fX ≫ sB)) :=
    ((CategoryTheory.Mod.comap φ'.hom.hom).obj
      ({ X := Over.mk (fX ≫ sB), mod := act } : CategoryTheory.Mod _ _)).mod
  have hφ' : actM'.smul = (φ'.hom.hom ▷ Over.mk (fX ≫ sB)) ≫ act.smul := rfl
  haveI : IsIso φ'.hom.hom := inferInstance
  haveI : IsIso φ.inv.hom := inferInstance
  have hinv : φ.inv.hom ≫ φ.hom.hom = 𝟙 _ := by
    exact congrArg Mon.Hom.hom φ.inv_hom_id
  have hψ : actM'.smul = ((φ'.hom.hom ≫ φ.inv.hom) ▷ Over.mk (fX ≫ sB)) ≫ actM.smul := by
    rw [hφ', hφ, comp_whiskerRight, Category.assoc, ← Category.assoc (φ.inv.hom ▷ _),
      ← comp_whiskerRight, hinv, id_whiskerRight, Category.id_comp]
  have transfer := homogeneousSections_zero_eq_and_isGoodQuotient_iff_of_isIso
    (φ'.hom.hom ≫ φ.inv.hom) actM actM' hψ
  have hπ' : IsGoodQuotient (X := Over.mk (fX ≫ sB)) M' π := (transfer.2 π).2 hπ
  have hι' : ∀ (V : Y.Opens) (_ : IsAffineOpen V) (hO : IsAffineOpen (π ⁻¹ᵁ V)),
      let U : X.affineOpens := ⟨π ⁻¹ᵁ V, hO⟩
      let J : ℤ → Ideal Γ(X, U) := fun e ↦ (weightedSectionIdeal K d e).ideal U
      let R : M' → AddSubgroup Γ(X, U) := fun χ ↦ homogeneousSections χ (Over.mk (fX ≫ sB)) U.1
      (∀ e : ℤ, Function.Injective (ι V e)) ∧
      (∀ e : ℕ, Set.range (ι V e) = (J e : Set Γ(X, U)) ∩ (R 0 : Set Γ(X, U))) ∧
      (∀ (e : ℤ) (x y : (𝒜.piece e).val.obj (op V)), ι V e (x + y) = ι V e x + ι V e y) ∧
      (∀ (e : ℤ) (r : Y.ringCatSheaf.obj.obj (op V)) (x : (𝒜.piece e).val.obj (op V)),
        ι V e (r • x) = π.app V r * ι V e x) ∧
      (∀ (i j : ℤ) (x : (𝒜.piece i).val.obj (op V)) (y : (𝒜.piece j).val.obj (op V)),
        ι V (i + j) ((𝒜.mul i j).app (op V) x y) = ι V i x * ι V j y) ∧
      ι V 0 (𝒜.one.eval (op V)) = 1 ∧
      (∀ (V' : Y.Opens) (_ : IsAffineOpen V') (h : V' ≤ V) (e : ℤ)
        (x : (𝒜.piece e).val.obj (op V)),
        ι V' e ((𝒜.piece e).val.map (homOfLE h).op x) =
          X.presheaf.map (homOfLE (Scheme.Hom.preimage_mono π h)).op (ι V e x)) := by
    intro V hV hO U J R
    obtain ⟨h1, h2, h3, h4, h5, h6, h7⟩ := hι V hV hO
    refine ⟨h1, fun e => ?_, h3, h4, h5, h6, h7⟩
    rw [h2 e]
    have := transfer.1 (π ⁻¹ᵁ V)
    exact congrArg (fun S : AddSubgroup Γ(X, π ⁻¹ᵁ V) => ((J e : Set Γ(X, U)) ∩ (S : Set Γ(X, U))))
      this.symm
  have hcob : ∃ _ : ModObj ((Spec (.of k[T;T⁻¹])).asOver (Spec (.of k)))
        (Over.mk (σ ≫ fX ≫ sB)), IsCobordantBlowup (fX ≫ sB) K d σ s := by
    obtain ⟨a, -, hc⟩ := isCobordantBlowup
    exact ⟨a, hc⟩
  obtain ⟨π', hGl, huniq, hcomp, hpre⟩ := IsGoodQuotient.exists_unique_glue_localQuotientMaps
    hB S M' φ' hφ' hπ' K d comap_weightedSectionIdeal σ s act' hcob smul_comp_σ smul_s 𝒜 h₁ h₂ h₃
    ι hι'
  refine ⟨π', ?_, hcomp, ?_, ?_⟩
  · intro M'' _ φ'' actM'' hact
    letI actM''' : ModObj ((Spec (.of (AddMonoidAlgebra k M''))).asOver (Spec (.of k)))
      (Over.mk (σ ≫ fX ≫ sB)) := actM''
    exact IsGoodQuotient.isGoodQuotient_of_glue_localQuotientMaps hB S M' φ' hφ' hπ' K d
      comap_weightedSectionIdeal σ s act' hcob smul_comp_σ smul_s 𝒜 h₁ h₂ h₃ ι hι' π' hGl M'' φ''
      hact
  · intro V E hE h y hy
    exact hpre V E hE h y hy
  · refine isGrothendieckProjective_relativeProjToBase 𝒮 h₀ ?_
    intro y
    obtain ⟨W₁, hW₁, hyW, -⟩ := exists_isAffineOpen_mem_and_subset (x := y) (U := ⊤) trivial
    refine ⟨W₁, hyW, hW₁, ?_⟩
    haveI : IsAffineHom π := hπ.1
    have hO : IsAffineOpen (π ⁻¹ᵁ W₁) := hW₁.preimage π
    obtain ⟨hinj, hrange, hadd, hsmul, hmul, hone, -⟩ := hι W₁ hW₁ hO
    exact (IsGoodQuotient.finiteType_invariantReesAlgebra (p := fX ≫ sB) M φ hφ hπ K d
      comap_weightedSectionIdeal W₁ hW₁).2 𝒜 h₁ h₂ h₃ (ι W₁) hinj hrange hadd hsmul hmul hone

end MMP
