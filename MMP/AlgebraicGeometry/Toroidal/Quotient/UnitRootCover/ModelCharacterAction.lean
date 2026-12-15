module
public import MMP.Attr
public import MMP.AlgebraicGeometry.DiagonalizableAction.HomogeneousSections
public import MMP.AlgebraicGeometry.Toroidal.Quotient.UnitRootCover.GradingDiagonalizableAction
public import MMP.AlgebraicGeometry.Toroidal.Quotient.UnitRootCover.ModelCoordinateRing
import all MMP.AlgebraicGeometry.DiagonalizableAction.ActionGrading

/-!
# Actions of a diagonalizable group on a model through a character

Let `B` be a `k`-scheme, `V ⊆ B` an affine open, `E` a set, `u_e ∈ 𝒪(V)` for `e ∈ E`, `Q` a
commutative monoid, `θ : ℕ^E → Q` a homomorphism, and
`M = V ×_{𝔸^E} Spec k[Q] × 𝔸^ι` the model formed with `u = (u_e)_e : V → 𝔸^E = Spec k[ℕ^E]` and
`Spec k[θ]`, with projections `pr_V : M → V`, `ϖ : M → Spec k[Q]` and the coordinates `z_j` of
`𝔸^ι`. Let `H = Spec k[N]` be a diagonalizable group and `χ : Q → N` a homomorphism with
`χ ∘ θ = 0`. Then `H` acts on `M` *through `χ`*: there is an action commuting with `pr_V`, for
which every monomial `ϖ^* χ^q` is homogeneous of degree `χ(q)` and every coordinate `z_j` is
invariant.

The action is that of the grading `𝒪(M) = ⨁_λ 𝒪(V) ⊗_{k[ℕ^E]} k[Q]^{(λ)} ⊗_k k[z]`, where
`k[Q]^{(λ)}` is spanned by the `χ^q` with `χ(q) = λ`; this is a decomposition of `k[ℕ^E]`-modules
because `χ ∘ θ = 0`.

## Main results

* `exists_modObj_toroidalModel_through`: an action of `Spec k[N]` on the model
  `V ×_{𝔸^E} Spec k[Q] × 𝔸^ι` through a homomorphism `χ : Q → N` with `χ ∘ θ = 0`.

## Implementation notes

* As in `homogeneousSections`, `H` is `Spec k[N]` viewed over `Spec k`, and an action is a
  `CategoryTheory.ModObj` structure on the model viewed over `Spec k` through `B`.
* `ℕ^E` is `E →₀ ℕ`, so `𝔸^E = Spec k[ℕ^E]` is the spectrum of `MvPolynomial E k`, and
  `u : V → 𝔸^E` is given by the ring map sending the variable `X e` to `u_e`.
* The model `M` is the affine space `𝔸(ι; V ×_{𝔸^E} Spec k[Q])` over the fibre product. It is a
  `k`-scheme through `pr_V : M → V ⊆ B`, and the condition that the action commutes with `pr_V` is
  stated for `pr_V` as a morphism to `V`.
* Abramovich and Karu work over `ℂ`, with `N = X(H)` for a finite subgroup `H` of a torus and
  finitely many coordinates `z_1, …, z_k`. The statement holds over any field `k`, for any
  commutative monoid `N` and any index type `ι` of coordinates.

## References

* [D. Abramovich, K. Karu, *Weak semistable reduction in characteristic 0*]
-/

@[expose] public section

open CategoryTheory CategoryTheory.Limits MonoidalCategory CartesianMonoidalCategory
  AlgebraicGeometry

universe u

namespace MMP

section alg

open TensorProduct

variable {k : Type*} [CommRing k]

private lemma algHom_ext_of_closure {A Z : Type*} [CommRing A] [Algebra k A] [CommRing Z]
    [Algebra k Z] (S : Set A) (hS : Subring.closure S = ⊤) (F G : A →ₐ[k] Z)
    (h : ∀ g ∈ S, F g = G g) : F = G := by
  ext x
  have hle : Subring.closure S ≤ RingHom.eqLocus (F : A →+* Z) (G : A →+* Z) :=
    Subring.closure_le.2 h
  exact hle (hS ▸ Subring.mem_top x)

private theorem counit_coassoc_of_gens {N : Type*} [AddCommMonoid N] [DecidableEq N]
    {A : Type*} [CommRing A]
    [Algebra k A] (δ : A →ₐ[k] AddMonoidAlgebra k N ⊗[k] A) (S : Set A)
    (hS : Subring.closure S = ⊤)
    (hδ : ∀ g ∈ S, ∃ l : N, δ g = AddMonoidAlgebra.single l (1 : k) ⊗ₜ[k] g) :
    (Algebra.TensorProduct.map (Bialgebra.counitAlgHom k (AddMonoidAlgebra k N))
        (AlgHom.id k A)).comp δ = (Algebra.TensorProduct.lid k A).symm.toAlgHom ∧
    (Algebra.TensorProduct.map (Bialgebra.comulAlgHom k (AddMonoidAlgebra k N))
        (AlgHom.id k A)).comp δ =
      ((Algebra.TensorProduct.assoc k k k (AddMonoidAlgebra k N) (AddMonoidAlgebra k N)
        A).symm.toAlgHom).comp
        ((Algebra.TensorProduct.map (AlgHom.id k (AddMonoidAlgebra k N)) δ).comp δ) := by
  refine ⟨algHom_ext_of_closure S hS _ _ fun g hg => ?_,
    algHom_ext_of_closure S hS _ _ fun g hg => ?_⟩
  · obtain ⟨l, hl⟩ := hδ g hg
    simp [hl]
  · obtain ⟨l, hl⟩ := hδ g hg
    simp only [AlgHom.comp_apply, hl, Algebra.TensorProduct.map_tmul, AlgHom.id_apply,
      AlgEquiv.toAlgHom_eq_coe, AlgHom.coe_coe]
    rw [comul_single_eq]
    symm
    exact Algebra.TensorProduct.assoc_symm_tmul (T := k) k k (AddMonoidAlgebra k N) _ _ _

private theorem exists_delta {Q N ι : Type*} [AddCommMonoid Q] [AddCommMonoid N] [DecidableEq N]
    (χ : Q →+ N) {R T A : Type*} [CommRing R] [CommRing T] [Algebra R T] [CommRing A]
    [Algebra k A] [Algebra R (AddMonoidAlgebra k Q)]
    (eM : A ≃+* MvPolynomial ι (T ⊗[R] AddMonoidAlgebra k Q))
    (u : T →+* A) (m : Q → A) (z : ι → A)
    (hu : ∀ t, eM (u t) = MvPolynomial.C (t ⊗ₜ 1))
    (hm : ∀ q, eM (m q) = MvPolynomial.C (1 ⊗ₜ AddMonoidAlgebra.of' k Q q))
    (hz : ∀ j, eM (z j) = MvPolynomial.X j)
    (hk : ∀ c : k, eM (algebraMap k A c) = MvPolynomial.C (1 ⊗ₜ AddMonoidAlgebra.single 0 c))
    (hθ : ∀ (r : R) (q : Q), (algebraMap R (AddMonoidAlgebra k Q) r).coeff q ≠ 0 → χ q = 0) :
    ∃ δ : A →ₐ[k] AddMonoidAlgebra k N ⊗[k] A,
      (∀ t, δ (u t) = AddMonoidAlgebra.single 0 (1 : k) ⊗ₜ[k] u t) ∧
      (∀ q, δ (m q) = AddMonoidAlgebra.single (χ q) (1 : k) ⊗ₜ[k] m q) ∧
      ∀ j, δ (z j) = AddMonoidAlgebra.single 0 (1 : k) ⊗ₜ[k] z j := by
  classical
  let Y := AddMonoidAlgebra k N ⊗[k] A
  letI : Algebra R Y := ((Algebra.TensorProduct.includeRight : A →ₐ[k] Y).toRingHom.comp
    (u.comp (algebraMap R T))).toAlgebra
  have hm0 : m 0 = 1 := by
    apply eM.injective
    rw [hm, map_one]
    simp [AddMonoidAlgebra.of']
    rfl
  have hmadd : ∀ q q', m (q + q') = m q * m q' := by
    intro q q'
    apply eM.injective
    rw [map_mul, hm, hm, hm, ← MvPolynomial.C_mul, Algebra.TensorProduct.tmul_mul_tmul]
    simp [AddMonoidAlgebra.of', AddMonoidAlgebra.single_mul_single]
  let mhom : AddMonoidAlgebra k Q →ₐ[k] A :=
    AddMonoidAlgebra.lift k A Q
      { toFun := fun q => m (Multiplicative.toAdd q)
        map_one' := hm0
        map_mul' := fun q q' => hmadd _ _ }
  have hmhom_apply : ∀ s, mhom s = s.coeff.sum fun a b => b • m a := fun s => by
    simp [mhom, AddMonoidAlgebra.lift_apply]
  have hmhom_single : ∀ (q : Q) (c : k), mhom (AddMonoidAlgebra.single q c) = c • m q := by
    intro q c
    simp [mhom]
  have heM_mhom : ∀ s : AddMonoidAlgebra k Q, eM (mhom s) = MvPolynomial.C (1 ⊗ₜ s) := by
    intro s
    induction s using AddMonoidAlgebra.induction_linear with
    | zero => simp
    | add s s' hs hs' => rw [map_add, map_add, hs, hs', TensorProduct.tmul_add, map_add]
    | single q c =>
      have : (AddMonoidAlgebra.single q c : AddMonoidAlgebra k Q) =
          AddMonoidAlgebra.single 0 c * AddMonoidAlgebra.of' k Q q := by
        simp [AddMonoidAlgebra.of', AddMonoidAlgebra.single_mul_single]
      rw [this, map_mul, map_mul]
      have h1 : mhom (AddMonoidAlgebra.single 0 c) = algebraMap k A c := by
        rw [hmhom_single, hm0, Algebra.algebraMap_eq_smul_one]
      have h2 : mhom (AddMonoidAlgebra.of' k Q q) = m q := by
        simp [mhom, AddMonoidAlgebra.of']
      rw [h1, h2, hk, hm, ← MvPolynomial.C_mul, Algebra.TensorProduct.tmul_mul_tmul, mul_one]
  have hχ0 : χ 0 = 0 := map_zero χ
  let g : AddMonoidAlgebra k Q →ₐ[k] Y :=
    AddMonoidAlgebra.lift k Y Q
      { toFun := fun q => AddMonoidAlgebra.single (χ (Multiplicative.toAdd q)) (1 : k) ⊗ₜ[k]
          m (Multiplicative.toAdd q)
        map_one' := by
          simp only [toAdd_one, hχ0, hm0]
          rfl
        map_mul' := fun q q' => by
          simp only [toAdd_mul, map_add, hmadd]
          change _ = ((_ ⊗ₜ[k] _ : AddMonoidAlgebra k N ⊗[k] A)) * (_ ⊗ₜ[k] _)
          rw [Algebra.TensorProduct.tmul_mul_tmul, AddMonoidAlgebra.single_mul_single, mul_one] }
  have hg_of : ∀ q, g (AddMonoidAlgebra.of' k Q q) =
      AddMonoidAlgebra.single (χ q) (1 : k) ⊗ₜ[k] m q := by
    intro q
    simp [g, AddMonoidAlgebra.of']
  have hg_sum : ∀ s : AddMonoidAlgebra k Q, g s =
      s.coeff.sum fun a b => b • (AddMonoidAlgebra.single (χ a) (1 : k) ⊗ₜ[k] m a) := by
    intro s
    simp [g, AddMonoidAlgebra.lift_apply]
  have hmhom_alg : ∀ r : R, mhom (algebraMap R (AddMonoidAlgebra k Q) r) =
      u (algebraMap R T r) := by
    intro r
    apply eM.injective
    rw [heM_mhom, hu]
    congr 1
    rw [Algebra.algebraMap_eq_smul_one, Algebra.algebraMap_eq_smul_one, TensorProduct.smul_tmul,
      TensorProduct.tmul_smul]
  have hg_alg : ∀ r : R, g (algebraMap R (AddMonoidAlgebra k Q) r) = algebraMap R Y r := by
    intro r
    set s := algebraMap R (AddMonoidAlgebra k Q) r with hs
    have h1 : g s = Algebra.TensorProduct.includeRight (mhom s) := by
      rw [hg_sum, hmhom_apply, Finsupp.sum, Finsupp.sum, map_sum]
      refine Finset.sum_congr rfl fun a ha => ?_
      have : χ a = 0 := hθ r a (Finsupp.mem_support_iff.1 ha)
      rw [this, map_smul, Algebra.TensorProduct.includeRight_apply, ← AddMonoidAlgebra.one_def]
    rw [h1, hmhom_alg]
    rfl
  let f' : T →ₐ[R] Y :=
    { toRingHom := (Algebra.TensorProduct.includeRight : A →ₐ[k] Y).toRingHom.comp u
      commutes' := fun r => rfl }
  let g' : AddMonoidAlgebra k Q →ₐ[R] Y :=
    { toRingHom := g.toRingHom
      commutes' := hg_alg }
  let Φ : T ⊗[R] AddMonoidAlgebra k Q →ₐ[R] Y :=
    Algebra.TensorProduct.lift f' g' (fun _ _ => Commute.all _ _)
  let Ψ : MvPolynomial ι (T ⊗[R] AddMonoidAlgebra k Q) →+* Y :=
    MvPolynomial.eval₂Hom (Φ : T ⊗[R] AddMonoidAlgebra k Q →+* Y)
      (fun j => Algebra.TensorProduct.includeRight (z j))
  let δ : A →ₐ[k] Y :=
    { toRingHom := Ψ.comp eM.toRingHom
      commutes' := fun c => by
        have h1 : (AddMonoidAlgebra.single 0 c : AddMonoidAlgebra k Q) = algebraMap k _ c := by
          rw [Algebra.algebraMap_eq_smul_one, AddMonoidAlgebra.one_def,
            AddMonoidAlgebra.smul_single]
          simp
        show Ψ (eM (algebraMap k A c)) = _
        rw [hk, MvPolynomial.eval₂Hom_C]
        show Φ _ = _
        rw [Algebra.TensorProduct.lift_tmul]
        rw [map_one, one_mul]
        show g _ = _
        rw [h1, AlgHom.commutes] }
  refine ⟨δ, fun t => ?_, fun q => ?_, fun j => ?_⟩
  · show Ψ (eM (u t)) = _
    rw [hu, MvPolynomial.eval₂Hom_C]
    show Φ _ = _
    rw [Algebra.TensorProduct.lift_tmul]
    show _ * g 1 = _
    rw [map_one, mul_one, ← AddMonoidAlgebra.one_def]
    rfl
  · show Ψ (eM (m q)) = _
    rw [hm, MvPolynomial.eval₂Hom_C]
    show Φ _ = _
    rw [Algebra.TensorProduct.lift_tmul]
    rw [map_one, one_mul]
    exact hg_of q
  · show Ψ (eM (z j)) = _
    rw [hz, MvPolynomial.eval₂Hom_X']
    rw [Algebra.TensorProduct.includeRight_apply, ← AddMonoidAlgebra.one_def]

/-- The ring of functions of the model carries an `N`-grading in which the functions pulled back
from `V` and the coordinates have degree `0` and `ϖ^* χ^q` has degree `χ(q)`. -/
private theorem exists_grading {Q N ι : Type*} [AddCommMonoid Q] [AddCommMonoid N] [DecidableEq N]
    (χ : Q →+ N) {R T A : Type*} [CommRing R] [CommRing T] [Algebra R T] [CommRing A]
    [Algebra k A] [Algebra R (AddMonoidAlgebra k Q)]
    (eM : A ≃+* MvPolynomial ι (T ⊗[R] AddMonoidAlgebra k Q))
    (u : T →+* A) (m : Q → A) (z : ι → A)
    (hu : ∀ t, eM (u t) = MvPolynomial.C (t ⊗ₜ 1))
    (hm : ∀ q, eM (m q) = MvPolynomial.C (1 ⊗ₜ AddMonoidAlgebra.of' k Q q))
    (hz : ∀ j, eM (z j) = MvPolynomial.X j)
    (hk : ∀ c : k, eM (algebraMap k A c) = MvPolynomial.C (1 ⊗ₜ AddMonoidAlgebra.single 0 c))
    (hθ : ∀ (r : R) (q : Q), (algebraMap R (AddMonoidAlgebra k Q) r).coeff q ≠ 0 → χ q = 0)
    (hgen : Subring.closure (Set.range (algebraMap k A) ∪ Set.range u ∪ Set.range m ∪
      Set.range z) = ⊤) :
    ∃ 𝒜 : N → Submodule k A, DirectSum.IsInternal 𝒜 ∧ SetLike.GradedMonoid 𝒜 ∧
      (∀ t, u t ∈ 𝒜 0) ∧ (∀ q, m q ∈ 𝒜 (χ q)) ∧ ∀ j, z j ∈ 𝒜 0 := by
  obtain ⟨δ, h1, h2, h3⟩ := exists_delta (k := k) χ eM u m z hu hm hz hk hθ
  obtain ⟨hc, hco⟩ := counit_coassoc_of_gens δ _ hgen (by
    rintro g (((⟨c, rfl⟩ | ⟨t, rfl⟩) | ⟨q, rfl⟩) | ⟨j, rfl⟩)
    · refine ⟨0, ?_⟩
      rw [AlgHom.commutes, Algebra.TensorProduct.algebraMap_apply, ← AddMonoidAlgebra.one_def]
      rw [Algebra.algebraMap_eq_smul_one, Algebra.algebraMap_eq_smul_one, TensorProduct.smul_tmul,
        TensorProduct.tmul_smul]
    · exact ⟨0, h1 t⟩
    · exact ⟨χ q, h2 q⟩
    · exact ⟨0, h3 j⟩)
  refine ⟨piece δ, isInternal_piece δ hc hco,
    { one_mem := one_mem_piece _
      mul_mem := fun _ _ _ _ hi hj => mul_mem_piece _ hi hj }, h1, h2, h3⟩

end alg

section transport

variable {k : Type u} [Field k] {M : Type u} [AddCommMonoid M]

/-- Transport of an action along an isomorphism of the acted-on object. -/
private noncomputable abbrev modObjOfIso {G Y X : Over (Spec (.of k))} [MonObj G] [ModObj G Y]
    (e : Y ≅ X) : ModObj G X :=
  haveI : IsMonHom (Iso.refl G).hom := inferInstanceAs (IsMonHom (𝟙 G))
  ModObj.ofIso (Iso.refl G) e

private theorem modObjOfIso_smul {G Y X : Over (Spec (.of k))} [MonObj G] [ModObj G Y]
    (e : Y ≅ X) :
    @ModObj.smul _ _ _ _ _ _ _ _ _ (modObjOfIso e) =
      (G ◁ e.inv) ≫ ModObj.smul (M := G) (X := Y) ≫ e.hom := by
  show (MonoidalLeftActionStruct.actionHom (Iso.refl G).inv e.inv ≫
    ModObj.smul (M := G) (X := Y) ≫ e.hom) = _
  simp [MonoidalLeftAction.actionHom_def']

private theorem eq_mul_iff_of_iso {P Q Y X Z : Scheme.{u}} (ψ : P ≅ Q) (S Sn : Q ⟶ Y)
    (F : Q ⟶ Z) (E : Y ⟶ X) (w : Γ(Z, ⊤)) (x : Γ(X, ⊤)) :
    (ψ.hom ≫ S ≫ E).appTop x = (ψ.hom ≫ F).appTop w * (ψ.hom ≫ Sn ≫ E).appTop x ↔
      S.appTop (E.appTop x) = F.appTop w * Sn.appTop (E.appTop x) := by
  have hinj := appTop_injective ψ
  simp only [Scheme.Hom.comp_appTop, CommRingCat.comp_apply]
  rw [← map_mul, hinj.eq_iff]

private theorem mem_homogeneousSections_modObjOfIso (χ : M) {Y X : Over (Spec (.of k))}
    (instY : ModObj ((Spec (.of (AddMonoidAlgebra k M))).asOver (Spec (.of k))) Y) (e : Y ≅ X)
    (x : Γ(X.left, ⊤)) :
    x ∈ @homogeneousSections k _ M _ χ X (@modObjOfIso k _ _ Y X _ instY e) ⊤ ↔
      e.hom.left.appTop x ∈ @homogeneousSections k _ M _ χ Y instY ⊤ := by
  let G := (Spec (.of (AddMonoidAlgebra k M))).asOver (Spec (.of k))
  let ψiso : (G ⊗ X).left ≅ (G ⊗ Y).left :=
    (Over.forget _).mapIso (whiskerLeftIso G e.symm)
  have hψ : ψiso.hom = (G ◁ e.inv).left := rfl
  have hs : (@ModObj.smul _ _ _ _ _ _ _ _ _ (@modObjOfIso k _ _ Y X _ instY e)).left =
      ψiso.hom ≫ (@ModObj.smul _ _ _ _ _ _ _ _ _ instY).left ≫ e.hom.left := by
    rw [modObjOfIso_smul, hψ]
    simp
    rfl
  have hsnd : (snd G X).left = ψiso.hom ≫ (snd G Y).left ≫ e.hom.left := by
    have : (G ◁ e.inv) ≫ snd G Y ≫ e.hom = snd G X := by
      rw [← Category.assoc, whiskerLeft_snd, Category.assoc, e.inv_hom_id, Category.comp_id]
    rw [hψ, ← Over.comp_left, ← Over.comp_left, this]
  have hfst : (fst G X).left = ψiso.hom ≫ (fst G Y).left := by
    rw [hψ, ← Over.comp_left, whiskerLeft_fst]
  refine (mem_aux _ _ _ x).trans (Iff.trans ?_ (mem_aux _ _ _ _).symm)
  rw [hs, hsnd, hfst]
  exact eq_mul_iff_of_iso ψiso _ _ _ _ _ _

private theorem mem_homogeneousSections_top_iff (χ : M) (X : Over (Spec (.of k)))
    [ModObj ((Spec (.of (AddMonoidAlgebra k M))).asOver (Spec (.of k))) X]
    (x : Γ(X.left, ⊤)) :
    x ∈ homogeneousSections χ X ⊤ ↔
      (ModObj.smul (M := (Spec (.of (AddMonoidAlgebra k M))).asOver (Spec (.of k)))
          (X := X)).left.appTop x =
        (fst ((Spec (.of (AddMonoidAlgebra k M))).asOver (Spec (.of k))) X).left.appTop
          ((Scheme.ΓSpecIso (.of (AddMonoidAlgebra k M))).inv (AddMonoidAlgebra.of' k M χ)) *
          (snd ((Spec (.of (AddMonoidAlgebra k M))).asOver (Spec (.of k))) X).left.appTop x :=
  mem_aux _ _ _ x

private theorem eq_of_eq_mul_one {P Y Z : Scheme.{u}} (s pr : P ⟶ Y) (F : P ⟶ Z)
    (x : Γ(Y, ⊤)) (w : Γ(Z, ⊤)) (hw : w = 1)
    (h : s.appTop x = F.appTop w * pr.appTop x) : s.appTop x = pr.appTop x := by
  subst hw
  rw [map_one, one_mul] at h
  exact h

end transport

private lemma isoSpec_inv_appTop' (P : Scheme.{u}) [IsAffine P] :
    P.isoSpec.inv.appTop = (Scheme.ΓSpecIso Γ(P, ⊤)).inv := by
  rw [← cancel_mono (Scheme.ΓSpecIso Γ(P, ⊤)).hom, Iso.inv_hom_id, ← Scheme.toSpecΓ_appTop,
    ← Scheme.Hom.comp_appTop]
  have : P.isoSpec.hom = P.toSpecΓ := rfl
  rw [← this, Iso.hom_inv_id]
  rfl

private lemma isoSpec_inv_comp {k : Type u} [CommRing k] (P : Scheme.{u}) [IsAffine P]
    (g : P ⟶ Spec (.of k)) :
    P.isoSpec.inv ≫ g = Spec.map ((Scheme.ΓSpecIso (.of k)).inv ≫ g.appTop) := by
  have h := Scheme.toSpecΓ_naturality g
  have h2 : (Spec (.of k)).toSpecΓ = Spec.map (Scheme.ΓSpecIso (.of k)).hom := by
    simp
  rw [← cancel_epi P.isoSpec.hom]
  simp only [Iso.hom_inv_id_assoc]
  show _ = P.toSpecΓ ≫ _
  rw [Spec.map_comp, ← Category.assoc, ← h, h2]
  simp

/-- **Actions on a model through a character.** Let `V ⊆ B` be an affine open of a `k`-scheme,
`u_e ∈ 𝒪(V)` for `e ∈ E`, `θ : ℕ^E → Q` a homomorphism of commutative monoids and
`M = V ×_{𝔸^E} Spec k[Q] × 𝔸^ι`. For a homomorphism `χ : Q → N` with `χ ∘ θ = 0` there is an
action of `Spec k[N]` on `M` with `pr_V ∘ act = pr_V ∘ pr₂`, for which `ϖ^* χ^q` is homogeneous of
degree `χ(q)` for every `q ∈ Q` and every coordinate `z_j` of `𝔸^ι` is invariant. -/
@[mmp "lem_tzn1_qt_drop_units_model_action"]
public theorem exists_modObj_toroidalModel_through {k : Type u} [Field k] {B : Scheme.{u}}
    (sB : B ⟶ Spec (.of k)) {V : B.Opens} (hV : IsAffineOpen V) {E : Type u}
    (u : E → Γ(B, V)) {Q : Type u} [AddCommMonoid Q] (θ : (E →₀ ℕ) →+ Q) (ι : Type u)
    {N : Type u} [AddCommMonoid N] (χ : Q →+ N) (hχ : χ.comp θ = 0) :
    -- the group `H = Spec k[N]`
    let G := (Spec (.of (AddMonoidAlgebra k N))).asOver (Spec (.of k))
    -- the morphism `u : V ⟶ 𝔸^E`
    let a : V.toScheme ⟶ Spec (.of (AddMonoidAlgebra k (E →₀ ℕ))) :=
      V.toScheme.toSpecΓ ≫ Spec.map (CommRingCat.ofHom
        (MvPolynomial.eval₂Hom ((Scheme.ΓSpecIso (.of k)).inv ≫ (V.ι ≫ sB).appTop).hom
          fun e : E ↦ V.topIso.inv (u e)) :
          CommRingCat.of (AddMonoidAlgebra k (E →₀ ℕ)) ⟶ Γ(V.toScheme, ⊤))
    -- the morphism `Spec k[Q] ⟶ 𝔸^E` induced by `θ`
    let c : Spec (.of (AddMonoidAlgebra k Q)) ⟶ Spec (.of (AddMonoidAlgebra k (E →₀ ℕ))) :=
      Spec.map (CommRingCat.ofHom (AddMonoidAlgebra.mapDomainRingHom k θ))
    -- the projection `pr_V : M ⟶ V ⊆ B`
    let prV : 𝔸(ι; pullback a c) ⟶ B :=
      (𝔸(ι; pullback a c) ↘ pullback a c) ≫ pullback.fst a c ≫ V.ι
    -- the projection `ϖ : M ⟶ Spec k[Q]`
    let prQ : 𝔸(ι; pullback a c) ⟶ Spec (.of (AddMonoidAlgebra k Q)) :=
      (𝔸(ι; pullback a c) ↘ pullback a c) ≫ pullback.snd a c
    ∃ (_ : ModObj G (Over.mk (prV ≫ sB))),
      -- `pr_V (h · x) = pr_V x`
      (ModObj.smul (M := G) (X := Over.mk (prV ≫ sB))).left ≫
          (𝔸(ι; pullback a c) ↘ pullback a c) ≫ pullback.fst a c =
        (snd G (Over.mk (prV ≫ sB))).left ≫
          (𝔸(ι; pullback a c) ↘ pullback a c) ≫ pullback.fst a c ∧
      -- `ϖ^* χ^q` is homogeneous of degree `χ(q)`
      (∀ q : Q, prQ.appTop ((Scheme.ΓSpecIso (.of (AddMonoidAlgebra k Q))).inv
          (AddMonoidAlgebra.of' k Q q)) ∈ homogeneousSections (χ q) (Over.mk (prV ≫ sB)) ⊤) ∧
      -- the coordinates `z_j` of `𝔸^ι` are invariant
      (∀ j : ι, AffineSpace.coord (pullback a c) j ∈
        homogeneousSections (0 : N) (Over.mk (prV ≫ sB)) ⊤) := by
  intro G a c prV prQ
  classical
  haveI : IsAffine V.toScheme := hV
  let φ : AddMonoidAlgebra k (E →₀ ℕ) →+* Γ(V.toScheme, ⊤) :=
    MvPolynomial.eval₂Hom ((Scheme.ΓSpecIso (.of k)).inv ≫ (V.ι ≫ sB).appTop).hom
      fun e : E ↦ V.topIso.inv (u e)
  letI inst1 : Algebra (AddMonoidAlgebra k (E →₀ ℕ)) Γ(V.toScheme, ⊤) := φ.toAlgebra
  letI inst2 : Algebra (AddMonoidAlgebra k (E →₀ ℕ)) (AddMonoidAlgebra k Q) :=
    (AddMonoidAlgebra.mapDomainRingHom k θ).toAlgebra
  obtain ⟨hMaff, ⟨eM, hpr, hmono, hcoord⟩, hgen⟩ :=
    IsAffineOpen.coordinateRing_affineSpace_pullback sB hV u θ ι
  haveI hM' : IsAffine 𝔸(ι; pullback a c) := hMaff
  let prV' : 𝔸(ι; pullback a c) ⟶ V.toScheme :=
    (𝔸(ι; pullback a c) ↘ pullback a c) ≫ pullback.fst a c
  let κ : k →+* Γ(𝔸(ι; pullback a c), ⊤) :=
    ((Scheme.ΓSpecIso (.of k)).inv ≫ (prV' ≫ V.ι ≫ sB).appTop).hom
  letI instk : Algebra k Γ(𝔸(ι; pullback a c), ⊤) := κ.toAlgebra
  let eM' : Γ(𝔸(ι; pullback a c), ⊤) ≃+*
      MvPolynomial ι (TensorProduct (AddMonoidAlgebra k (E →₀ ℕ)) Γ(V.toScheme, ⊤)
        (AddMonoidAlgebra k Q)) := eM
  have hpr' : ∀ f : Γ(V.toScheme, ⊤), eM' (prV'.appTop f) =
      MvPolynomial.C (f ⊗ₜ[AddMonoidAlgebra k (E →₀ ℕ)] (1 : AddMonoidAlgebra k Q)) := hpr
  have hmono' : ∀ q : Q, eM' (prQ.appTop ((Scheme.ΓSpecIso (.of (AddMonoidAlgebra k Q))).inv
      (AddMonoidAlgebra.of' k Q q))) = MvPolynomial.C
        ((1 : Γ(V.toScheme, ⊤)) ⊗ₜ[AddMonoidAlgebra k (E →₀ ℕ)] AddMonoidAlgebra.of' k Q q) :=
    hmono
  have hcoord' : ∀ l : ι, eM' (AffineSpace.coord (pullback a c) l) = MvPolynomial.X l := hcoord
  have hk : ∀ c' : k, eM' (algebraMap k Γ(𝔸(ι; pullback a c), ⊤) c') =
      MvPolynomial.C ((1 : Γ(V.toScheme, ⊤)) ⊗ₜ[AddMonoidAlgebra k (E →₀ ℕ)]
        AddMonoidAlgebra.single (0 : Q) c') := by
    intro c'
    let fc : Γ(V.toScheme, ⊤) := ((Scheme.ΓSpecIso (.of k)).inv ≫ (V.ι ≫ sB).appTop).hom c'
    have e : (prV' ≫ V.ι ≫ sB).appTop = (V.ι ≫ sB).appTop ≫ prV'.appTop :=
      Scheme.Hom.comp_appTop _ _
    have h1 : κ c' = prV'.appTop fc := by
      show (((Scheme.ΓSpecIso (.of k)).inv ≫ (prV' ≫ V.ι ≫ sB).appTop).hom) c' = _
      rw [e]
      rfl
    have h2 : fc = φ (MvPolynomial.C c') := by
      simp only [φ, MvPolynomial.eval₂Hom_C, fc]
    have h0 : algebraMap k Γ(𝔸(ι; pullback a c), ⊤) c' = κ c' := rfl
    rw [h0, h1, hpr']
    congr 1
    rw [h2]
    change (algebraMap (AddMonoidAlgebra k (E →₀ ℕ)) Γ(V.toScheme, ⊤) (MvPolynomial.C c')) ⊗ₜ[_]
      (1 : AddMonoidAlgebra k Q) = _
    rw [Algebra.algebraMap_eq_smul_one, TensorProduct.smul_tmul]
    rw [← Algebra.algebraMap_eq_smul_one]
    congr 1
    show AddMonoidAlgebra.mapDomainRingHom k θ (MvPolynomial.C c') = _
    simp [MvPolynomial.C_apply, MvPolynomial.monomial]
  have hθ : ∀ (r : AddMonoidAlgebra k (E →₀ ℕ)) (q : Q),
      (algebraMap (AddMonoidAlgebra k (E →₀ ℕ)) (AddMonoidAlgebra k Q) r).coeff q ≠ 0 →
        χ q = 0 := by
    intro r q hq
    change (AddMonoidAlgebra.mapDomain θ r).coeff q ≠ 0 at hq
    rw [AddMonoidAlgebra.coeff_mapDomain] at hq
    obtain ⟨e, -, rfl⟩ := Finset.mem_image.1
      (Finsupp.mapDomain_support (Finsupp.mem_support_iff.2 hq))
    exact DFunLike.congr_fun hχ e
  have hgen' : Subring.closure (Set.range (algebraMap k Γ(𝔸(ι; pullback a c), ⊤)) ∪
      Set.range (ConcreteCategory.hom prV'.appTop) ∪
      Set.range (fun q : Q => prQ.appTop ((Scheme.ΓSpecIso (.of (AddMonoidAlgebra k Q))).inv
        (AddMonoidAlgebra.of' k Q q))) ∪
      Set.range (AffineSpace.coord (pullback a c))) = ⊤ := hgen
  obtain ⟨𝒜, h𝒜, hg, hu𝒜, hm𝒜, hz𝒜⟩ := exists_grading (k := k) χ eM'
    (ConcreteCategory.hom prV'.appTop)
    (fun q => prQ.appTop ((Scheme.ΓSpecIso (.of (AddMonoidAlgebra k Q))).inv
      (AddMonoidAlgebra.of' k Q q)))
    (AffineSpace.coord (pullback a c)) hpr' hmono' hcoord' hk hθ hgen'
  haveI := hg
  obtain ⟨act, hact⟩ := exists_modObj_forall_mem_homogeneousSections_iff (k := k) 𝒜 h𝒜
  letI : ModObj G ((Spec (.of Γ(𝔸(ι; pullback a c), ⊤))).asOver (Spec (.of k))) := act
  have hprV : prV ≫ sB = prV' ≫ V.ι ≫ sB := by simp [prV, prV']
  have hw : (𝔸(ι; pullback a c)).isoSpec.inv ≫ (prV ≫ sB) =
      Spec.map (CommRingCat.ofHom κ) := by
    rw [isoSpec_inv_comp, hprV]
    rfl
  let eYX : (Spec (.of Γ(𝔸(ι; pullback a c), ⊤))).asOver (Spec (.of k)) ≅
      Over.mk (prV ≫ sB) := Over.isoMk (𝔸(ι; pullback a c)).isoSpec.symm hw
  letI instX : ModObj G (Over.mk (prV ≫ sB)) := modObjOfIso eYX
  have key : ∀ (l : N) (x : Γ(𝔸(ι; pullback a c), ⊤)), x ∈ 𝒜 l →
      x ∈ homogeneousSections l (Over.mk (prV ≫ sB)) ⊤ := by
    intro l x hx
    have hx2 : ConcreteCategory.hom eYX.hom.left.appTop x =
        ConcreteCategory.hom (Scheme.ΓSpecIso (.of Γ(𝔸(ι; pullback a c), ⊤))).inv x := by
      have := isoSpec_inv_appTop' (𝔸(ι; pullback a c))
      exact congr(ConcreteCategory.hom $this x)
    refine (mem_homogeneousSections_modObjOfIso l act eYX x).2 ?_
    rw [hx2]
    exact (hact l x).2 hx
  refine ⟨instX, ?_, fun q => key _ _ (hm𝒜 q), fun j => key _ _ (hz𝒜 j)⟩
  apply ext_of_isAffine
  refine CommRingCat.hom_ext (RingHom.ext fun f => ?_)
  have hf : prV'.appTop f ∈ homogeneousSections (0 : N) (Over.mk (prV ≫ sB)) ⊤ :=
    key 0 _ (hu𝒜 f)
  rw [mem_homogeneousSections_top_iff] at hf
  have h1 : (Scheme.ΓSpecIso (.of (AddMonoidAlgebra k N))).inv
      (AddMonoidAlgebra.of' k N 0) = 1 := by
    have : AddMonoidAlgebra.of' k N 0 = 1 := by
      simp [AddMonoidAlgebra.of', AddMonoidAlgebra.one_def]
    rw [this, map_one]
  simp only [Scheme.Hom.comp_appTop, CommRingCat.comp_apply]
  exact eq_of_eq_mul_one _ _ _ _ _ h1 hf

end MMP

end
