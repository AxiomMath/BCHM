module
public import MMP.AlgebraicGeometry.Toroidal.CobordantBlowup.Centre.ReesAlgebra
public import MMP.AlgebraicGeometry.Toroidal.CobordantBlowup.Centre.WeightedSectionIdealFiltration
public import MMP.AlgebraicGeometry.Singularities.CyclicCover.AlgebraSheaf
public import Mathlib.AlgebraicGeometry.Group.Affine
public import Mathlib.CategoryTheory.Monoidal.Mod
public import Mathlib.RingTheory.Bialgebra.MonoidAlgebra
public import StacksFrontier.AlgebraicGeometry.IdealSheafFromAffineFamily
public import StacksFrontier.AlgebraicGeometry.QuasiAffineSource.Basic
public import StacksFrontier.AlgebraicGeometry.RelativeSpec.CanonicalMorphism

/-!
# The relative spectrum of the Rees algebra of `K^{1/d}`

Let `Z` be a scheme over a field `k`, `K ⊆ 𝒪_Z` a quasi-coherent ideal sheaf and `d` an integer,
with Rees algebra `A(J) = ⨁_{e ∈ ℤ} J_e s^{-e} ⊆ 𝒪_Z[s, s⁻¹]` of `J = K^{1/d}`
(`weightedReesAlgebra`). Its relative spectrum `π : Spec_Z A(J) → Z` exists: it is an affine
morphism, over every affine open `U` of `Z` it is `Spec A(J)(U) → U`, the elements
`s ∈ A(J)(U)` glue to a global section `s̃`, and the grading of `A(J)` is an action
`a : 𝔾ₘ × Spec_Z A(J) → Spec_Z A(J)` of `𝔾ₘ = Spec k[λ, λ⁻¹]` over `Z`, with
`a^*(x) = λ^e · pr^*(x)` for every homogeneous `x = g s^{-e}` of degree `e`.

## Main results

* `exists_relativeSpec_weightedReesAlgebra`: the relative spectrum of `A(K^{1/d})`, with its
  section `s̃` and its `𝔾ₘ`-action, exists.

## Implementation notes

* Mathlib has no relative spectrum of a sheaf of algebras, and `A(J)` is given by its sections over
  affine opens, so the relative spectrum is stated by its properties: an affine morphism
  `π : Y ⟶ Z` with an isomorphism `π⁻¹(U) ≅ Spec A(J)(U)` over `U ≅ Spec 𝒪_Z(U)` for every affine
  open `U`. As in `IsCobordantBlowup`, the ring structure of `A(J)(U)` is that of the subalgebra
  `Algebra.adjoin 𝒪_Z(U) A(J)(U)` of `𝒪_Z(U)[s, s⁻¹]` it generates, the Laurent variable is
  `T = s`, and the action is a `CategoryTheory.ModObj` structure of the group scheme `𝔾ₘ` over
  `Spec k` on `Y` viewed over `Spec k` through `π ≫ p`, with coordinate `λ = T`.
* Włodarczyk states the result for a centre `J` on a log smooth `B`-scheme over `ℂ`. Only the
  quasi-coherence of the ideals `J_e` is used (they are `Scheme.IdealSheafData`), so the result is
  stated for an arbitrary ideal sheaf `K`, an arbitrary integer `d` and a scheme `Z` over an
  arbitrary field `k`.
* The proof realises `A(J)` as a sheaf of subalgebras of `q_* 𝒪_{Z × 𝔾ₘ}`, for the projection
  `q : Z × 𝔾ₘ → Z`, cut out locally by the coefficientwise condition `x_{-e} ∈ J_e` (the
  coefficientwise description holds for every `d`, since `J_e J_f ⊆ J_{e+f}`), takes its relative
  spectrum, and builds the action by gluing, over the affine opens of `Z`, the maps induced by the
  graded evaluation `x_e ↦ λ^e pr^* x_e`.

## References

* [J. Włodarczyk, *Functorial resolution except for toroidal locus. Toroidal compactification*]
-/

section ReesSpectrumAux

open CategoryTheory MonoidalCategory CartesianMonoidalCategory AlgebraicGeometry LaurentPolynomial
  Limits Opposite TensorProduct

universe u

namespace MMP.ReesSpec

section Ambient

variable {k : Type u} [Field k] {Z : Scheme.{u}} (p : Z ⟶ Spec (.of k))

/-- The structure morphism of the multiplicative group. -/
private noncomputable abbrev gmHom (k : Type u) [Field k] : Spec (.of k[T;T⁻¹]) ⟶ Spec (.of k) :=
  Spec.map (CommRingCat.ofHom (algebraMap k k[T;T⁻¹]))

/-- `Z × 𝔾ₘ`. -/
private noncomputable abbrev prodGm : Scheme.{u} := pullback p (gmHom k)

private noncomputable abbrev qGm : prodGm p ⟶ Z := pullback.fst p (gmHom k)

private noncomputable abbrev coordGm : Γ(prodGm p, ⊤) :=
  (pullback.snd p (gmHom k)).appTop ((Scheme.ΓSpecIso (.of k[T;T⁻¹])).inv (T 1))

variable {U : Z.Opens} (hU : IsAffineOpen U) [Algebra k Γ(Z, U)]
  (hcomp : hU.fromSpec ≫ p = Spec.map (CommRingCat.ofHom (algebraMap k Γ(Z, U))))

include hcomp in
/-- The open immersion `Spec (Γ(U) ⊗ k[T;T⁻¹]) → Z × 𝔾ₘ` onto `q⁻¹ U`. -/
private noncomputable def psiU : Spec (.of (Γ(Z, U) ⊗[k] k[T;T⁻¹])) ⟶ prodGm p :=
  (pullbackSpecIso k Γ(Z, U) k[T;T⁻¹]).inv ≫
    (pullback.congrHom hcomp rfl).inv ≫
    (pullbackRightPullbackFstIso p (gmHom k) hU.fromSpec).inv ≫
    pullback.snd hU.fromSpec (qGm p)

include hcomp in
private instance psiU_isOpenImmersion : IsOpenImmersion (psiU p hU hcomp) := by
  unfold psiU
  infer_instance

include hcomp in
private theorem psiU_comp_q : psiU p hU hcomp ≫ qGm p =
    Spec.map (CommRingCat.ofHom (Algebra.TensorProduct.includeLeftRingHom :
      Γ(Z, U) →+* Γ(Z, U) ⊗[k] k[T;T⁻¹])) ≫ hU.fromSpec := by
  unfold psiU
  simp only [Category.assoc]
  rw [← pullback.condition]
  have h3 := pullbackRightPullbackFstIso_hom_fst p (gmHom k) hU.fromSpec
  have h4 : (pullbackRightPullbackFstIso p (gmHom k) hU.fromSpec).inv ≫
      pullback.fst hU.fromSpec (qGm p) = pullback.fst (hU.fromSpec ≫ p) (gmHom k) :=
    (Iso.inv_comp_eq _).2 h3.symm
  rw [reassoc_of% h4]
  have h5 : (pullback.congrHom hcomp (rfl : gmHom k = gmHom k)).inv ≫
      pullback.fst (hU.fromSpec ≫ p) (gmHom k) =
      pullback.fst (Spec.map (CommRingCat.ofHom (algebraMap k Γ(Z, U)))) (gmHom k) := by
    simp [pullback.congrHom]
  rw [reassoc_of% h5]
  have h6 := pullbackSpecIso_inv_fst k Γ(Z, U) k[T;T⁻¹]
  rw [reassoc_of% h6]

include hcomp in
private theorem psiU_comp_snd : psiU p hU hcomp ≫ pullback.snd p (gmHom k) =
    Spec.map (CommRingCat.ofHom (Algebra.TensorProduct.includeRight :
      k[T;T⁻¹] →ₐ[k] Γ(Z, U) ⊗[k] k[T;T⁻¹]).toRingHom) := by
  unfold psiU
  simp only [Category.assoc]
  have h3 := pullbackRightPullbackFstIso_hom_snd p (gmHom k) hU.fromSpec
  have h4 : (pullbackRightPullbackFstIso p (gmHom k) hU.fromSpec).inv ≫
      pullback.snd hU.fromSpec (qGm p) ≫ pullback.snd p (gmHom k) =
      pullback.snd (hU.fromSpec ≫ p) (gmHom k) :=
    (Iso.inv_comp_eq _).2 h3.symm
  rw [h4]
  have h5 : (pullback.congrHom hcomp (rfl : gmHom k = gmHom k)).inv ≫
      pullback.snd (hU.fromSpec ≫ p) (gmHom k) =
      pullback.snd (Spec.map (CommRingCat.ofHom (algebraMap k Γ(Z, U)))) (gmHom k) := by
    simp [pullback.congrHom]
  rw [h5]
  have h6 := pullbackSpecIso_inv_snd k Γ(Z, U) k[T;T⁻¹]
  rw [h6]
  rfl

include hcomp in
private theorem psiU_opensRange : Scheme.Hom.opensRange (psiU p hU hcomp) = qGm p ⁻¹ᵁ U := by
  have h1 : Set.range ⇑(psiU p hU hcomp) = Set.range ⇑(pullback.snd hU.fromSpec (qGm p)) := by
    have e1 : psiU p hU hcomp =
        ((pullbackSpecIso k Γ(Z, U) k[T;T⁻¹]).inv ≫ (pullback.congrHom hcomp rfl).inv ≫
          (pullbackRightPullbackFstIso p (gmHom k) hU.fromSpec).inv) ≫
          pullback.snd hU.fromSpec (qGm p) := by
      unfold psiU; simp only [Category.assoc]
    haveI : IsIso ((pullbackSpecIso k Γ(Z, U) k[T;T⁻¹]).inv ≫ (pullback.congrHom hcomp rfl).inv ≫
          (pullbackRightPullbackFstIso p (gmHom k) hU.fromSpec).inv) := inferInstance
    have hs : Function.Surjective ⇑((pullbackSpecIso k Γ(Z, U) k[T;T⁻¹]).inv ≫
        (pullback.congrHom hcomp rfl).inv ≫
          (pullbackRightPullbackFstIso p (gmHom k) hU.fromSpec).inv) :=
      (Scheme.Hom.surjective _)
    rw [e1]
    simp only [Scheme.Hom.comp_apply]
    exact Function.Surjective.range_comp hs _
  apply TopologicalSpace.Opens.ext
  show Set.range ⇑(psiU p hU hcomp) = _
  have h2 : Scheme.Hom.opensRange hU.fromSpec = U := TopologicalSpace.Opens.ext hU.range_fromSpec
  rw [h1, IsOpenImmersion.range_pullbackSnd, h2]

private theorem bij_appLE {X Y : Scheme.{u}} (f : X ⟶ Y) [IsOpenImmersion f] (V : Y.Opens)
    (hV : V = f ''ᵁ ⊤) (e : ⊤ ≤ f ⁻¹ᵁ V) : Function.Bijective (f.appLE V ⊤ e) := by
  subst hV
  have := ConcreteCategory.bijective_of_isIso (Scheme.Hom.appIso f ⊤).hom
  rw [Scheme.Hom.appIso_hom'] at this
  exact this

include hcomp in
private theorem psiU_image_top : psiU p hU hcomp ''ᵁ ⊤ = qGm p ⁻¹ᵁ U := by
  rw [Scheme.Hom.image_top_eq_opensRange]
  exact psiU_opensRange p hU hcomp

include hcomp in
private theorem psiU_le : ⊤ ≤ psiU p hU hcomp ⁻¹ᵁ (qGm p ⁻¹ᵁ U) := by
  intro z _
  have : psiU p hU hcomp z ∈ (psiU p hU hcomp).opensRange := ⟨z, rfl⟩
  rw [psiU_opensRange p hU hcomp] at this
  exact this

/-- The sections of `Z × 𝔾ₘ` over `q⁻¹ U` as the tensor product. -/
private noncomputable def ambRingEquiv : Γ(prodGm p, qGm p ⁻¹ᵁ U) ≃+* Γ(Z, U) ⊗[k] k[T;T⁻¹] :=
  (RingEquiv.ofBijective ((psiU p hU hcomp).appLE (qGm p ⁻¹ᵁ U) ⊤ (psiU_le p hU hcomp)).hom
    (bij_appLE _ _ (psiU_image_top p hU hcomp).symm _)).trans
    (Scheme.ΓSpecIso (.of (Γ(Z, U) ⊗[k] k[T;T⁻¹]))).commRingCatIsoToRingEquiv

private theorem appLE_congr_hom' {P X : Scheme.{u}} {f g : P ⟶ X} (h : f = g) (U : X.Opens)
    (O : P.Opens) (e : O ≤ f ⁻¹ᵁ U) (e' : O ≤ g ⁻¹ᵁ U) : f.appLE U O e = g.appLE U O e' := by
  subst h; rfl

private theorem ΓSpec_hom_appTop_inv {A B : CommRingCat.{u}} (φ : A ⟶ B) (a : A) :
    (Scheme.ΓSpecIso B).hom ((Spec.map φ).appTop ((Scheme.ΓSpecIso A).inv a)) = φ a := by
  have key := Scheme.ΓSpecIso_naturality φ
  have key2 := congr($(key) ((Scheme.ΓSpecIso A).inv a))
  simp only [ConcreteCategory.comp_apply] at key2
  rw [key2]
  exact congrArg φ (ConcreteCategory.congr_hom (Iso.inv_hom_id (Scheme.ΓSpecIso A)) a)

private theorem appLE_top_top' {P X : Scheme.{u}} (f : P ⟶ X) (e : ⊤ ≤ f ⁻¹ᵁ ⊤) :
    f.appLE ⊤ ⊤ e = f.appTop := by
  rw [Scheme.Hom.appLE]
  have : P.presheaf.map (homOfLE e).op = 𝟙 _ := P.presheaf.map_id _
  rw [this]
  exact Category.comp_id _

private theorem fromSpec_appLE (e : ⊤ ≤ hU.fromSpec ⁻¹ᵁ U) :
    hU.fromSpec.appLE U ⊤ e = (Scheme.ΓSpecIso Γ(Z, U)).inv := by
  rw [Scheme.Hom.appLE, hU.fromSpec_app_self]
  simp [← Functor.map_comp]

include hcomp in
private theorem ambRingEquiv_app (r : Γ(Z, U)) :
    ambRingEquiv p hU hcomp ((qGm p).app U r) =
      (Algebra.TensorProduct.includeLeftRingHom : Γ(Z, U) →+* Γ(Z, U) ⊗[k] k[T;T⁻¹]) r := by
  have h1 := Scheme.Hom.appLE_comp_appLE (psiU p hU hcomp) (qGm p) U (qGm p ⁻¹ᵁ U) ⊤ le_rfl
    (psiU_le p hU hcomp)
  have h2 := congr($(h1) r)
  rw [CommRingCat.comp_apply, Scheme.Hom.appLE_eq_app] at h2
  have e0 : ∀ (e : ⊤ ≤ (psiU p hU hcomp ≫ qGm p) ⁻¹ᵁ U),
      (psiU p hU hcomp ≫ qGm p).appLE U ⊤ e =
        (Spec.map (CommRingCat.ofHom (Algebra.TensorProduct.includeLeftRingHom :
          Γ(Z, U) →+* Γ(Z, U) ⊗[k] k[T;T⁻¹])) ≫ hU.fromSpec).appLE U ⊤
          (by rw [← psiU_comp_q p hU hcomp]; exact e) :=
    fun e => appLE_congr_hom' (psiU_comp_q p hU hcomp) _ _ _ _
  rw [e0 _] at h2
  have h3 := congr($(Scheme.Hom.appLE_comp_appLE (Spec.map (CommRingCat.ofHom
    (Algebra.TensorProduct.includeLeftRingHom : Γ(Z, U) →+* Γ(Z, U) ⊗[k] k[T;T⁻¹]))) hU.fromSpec
    U ⊤ ⊤ (by simp) (by simp)) r)
  rw [CommRingCat.comp_apply, fromSpec_appLE] at h3
  show (Scheme.ΓSpecIso (.of (Γ(Z, U) ⊗[k] k[T;T⁻¹]))).hom
    (((psiU p hU hcomp).appLE (qGm p ⁻¹ᵁ U) ⊤ (psiU_le p hU hcomp)).hom
      ((Scheme.Hom.app (qGm p) U).hom r)) = _
  rw [h2, ← h3]
  simp only [appLE_top_top']
  exact ΓSpec_hom_appTop_inv (CommRingCat.ofHom
    (Algebra.TensorProduct.includeLeftRingHom : Γ(Z, U) →+* Γ(Z, U) ⊗[k] k[T;T⁻¹])) r

/-- The coordinate of `𝔾ₘ` restricted to `q⁻¹ U`. -/
private noncomputable abbrev coordU (U : Z.Opens) : Γ(prodGm p, qGm p ⁻¹ᵁ U) :=
  (prodGm p).presheaf.map (homOfLE (le_top : qGm p ⁻¹ᵁ U ≤ ⊤)).op (coordGm p)

include hcomp in
private theorem ambRingEquiv_coord :
    ambRingEquiv p hU hcomp (coordU p U) = (1 : Γ(Z, U)) ⊗ₜ[k] (T 1 : k[T;T⁻¹]) := by
  have h1 := Scheme.Hom.appLE_comp_appLE (psiU p hU hcomp) (pullback.snd p (gmHom k)) ⊤
    (qGm p ⁻¹ᵁ U) ⊤ (le_top) (psiU_le p hU hcomp)
  have h2 := congr($(h1) ((Scheme.ΓSpecIso (.of k[T;T⁻¹])).inv (T 1)))
  rw [CommRingCat.comp_apply] at h2
  have e0 : ∀ (e : ⊤ ≤ (psiU p hU hcomp ≫ pullback.snd p (gmHom k)) ⁻¹ᵁ ⊤),
      (psiU p hU hcomp ≫ pullback.snd p (gmHom k)).appLE ⊤ ⊤ e =
        (Spec.map (CommRingCat.ofHom (Algebra.TensorProduct.includeRight :
          k[T;T⁻¹] →ₐ[k] Γ(Z, U) ⊗[k] k[T;T⁻¹]).toRingHom)).appLE ⊤ ⊤ (by simp) :=
    fun e => appLE_congr_hom' (psiU_comp_snd p hU hcomp) _ _ _ _
  rw [e0 _] at h2
  simp only [appLE_top_top'] at h2
  show (Scheme.ΓSpecIso (.of (Γ(Z, U) ⊗[k] k[T;T⁻¹]))).hom
    (((psiU p hU hcomp).appLE (qGm p ⁻¹ᵁ U) ⊤ (psiU_le p hU hcomp)).hom
      (((pullback.snd p (gmHom k)).appLE ⊤ (qGm p ⁻¹ᵁ U) le_top).hom
        ((Scheme.ΓSpecIso (.of k[T;T⁻¹])).inv (T 1)))) = _
  rw [h2]
  exact ΓSpec_hom_appTop_inv (CommRingCat.ofHom (Algebra.TensorProduct.includeRight :
          k[T;T⁻¹] →ₐ[k] Γ(Z, U) ⊗[k] k[T;T⁻¹]).toRingHom) (T 1)

include hcomp in
/-- The Laurent polynomial ring over `Γ(U)` is the ring of sections of `Z × 𝔾ₘ` over `q⁻¹ U`. -/
private noncomputable def lamEquiv : Γ(Z, U)[T;T⁻¹] ≃+* Γ(prodGm p, qGm p ⁻¹ᵁ U) :=
  ((AddMonoidAlgebra.scalarTensorEquiv k (M := ℤ) Γ(Z, U)).symm : _ ≃ₐ[_] _).toRingEquiv.trans
    (ambRingEquiv p hU hcomp).symm

include hcomp in
private theorem lamEquiv_C (r : Γ(Z, U)) : lamEquiv p hU hcomp (C r) = (qGm p).app U r := by
  unfold lamEquiv
  rw [RingEquiv.trans_apply]
  apply (ambRingEquiv p hU hcomp).injective
  rw [RingEquiv.apply_symm_apply, ambRingEquiv_app]
  have : (C r : Γ(Z, U)[T;T⁻¹]) = AddMonoidAlgebra.single 0 r := by
    rw [single_eq_C_mul_T]; simp
  rw [this]
  show (AddMonoidAlgebra.scalarTensorEquiv k (M := ℤ) Γ(Z, U)).symm _ = _
  rw [AddMonoidAlgebra.scalarTensorEquiv_symm_single]
  rfl

include hcomp in
private theorem lamEquiv_T : lamEquiv p hU hcomp (T 1) = coordU p U := by
  unfold lamEquiv
  rw [RingEquiv.trans_apply]
  apply (ambRingEquiv p hU hcomp).injective
  rw [RingEquiv.apply_symm_apply, ambRingEquiv_coord]
  have : (T 1 : Γ(Z, U)[T;T⁻¹]) = AddMonoidAlgebra.single 1 1 := rfl
  rw [this]
  show (AddMonoidAlgebra.scalarTensorEquiv k (M := ℤ) Γ(Z, U)).symm _ = _
  rw [AddMonoidAlgebra.scalarTensorEquiv_symm_single]
  rfl

end Ambient

section Natural

variable {k : Type u} [Field k] {Z : Scheme.{u}} (p : Z ⟶ Spec (.of k))

/-- The `k`-algebra structure on the sections over an affine open. -/
private noncomputable def algHomU {U : Z.Opens} (hU : IsAffineOpen U) : k →+* Γ(Z, U) :=
  (Spec.preimage (hU.fromSpec ≫ p)).hom

private theorem fromSpec_comp_p {U : Z.Opens} (hU : IsAffineOpen U) :
    hU.fromSpec ≫ p = Spec.map (CommRingCat.ofHom (algHomU p hU)) := by
  show _ = Spec.map (Spec.preimage (hU.fromSpec ≫ p))
  rw [Spec.map_preimage]

private theorem laurent_ringHom_ext {R B : Type*} [CommRing R] [CommRing B]
    (f g : R[T;T⁻¹] →+* B) (h1 : ∀ a, f (C a) = g (C a)) (h2 : f (T 1) = g (T 1)) : f = g := by
  have hinv : f (T (-1)) = g (T (-1)) := by
    have e1 : f (T (-1)) * f (T 1) = 1 := by rw [← map_mul, ← T_add]; simp
    have e2 : f (T 1) * g (T (-1)) = 1 := by rw [h2, ← map_mul, ← T_add]; simp
    exact left_inv_eq_right_inv e1 e2
  have hT : ∀ n : ℤ, f (T n) = g (T n) := by
    intro n
    induction n using Int.induction_on with
    | zero => simp
    | succ i hi =>
      have : (T ((i : ℤ) + 1) : R[T;T⁻¹]) = T i * T 1 := by rw [T_add]
      rw [this, map_mul, map_mul, hi, h2]
    | pred i hi =>
      have : (T (-(i : ℤ) - 1) : R[T;T⁻¹]) = T (-i) * T (-1) := by
        rw [← T_add]; congr 1
      rw [this, map_mul, map_mul, hi, hinv]
  exact AddMonoidAlgebra.ringHom_ext h1 hT

/-- `Γ(U)[T;T⁻¹] ≃ Γ(Z × 𝔾ₘ, q⁻¹ U)` for an affine open `U`. -/
private noncomputable def lamU (U : Z.affineOpens) :
    Γ(Z, U.1)[T;T⁻¹] ≃+* Γ(prodGm p, qGm p ⁻¹ᵁ U.1) :=
  letI : Algebra k Γ(Z, U.1) := (algHomU p U.2).toAlgebra
  lamEquiv p U.2 (fromSpec_comp_p p U.2)

private theorem lamU_C (U : Z.affineOpens) (r : Γ(Z, U.1)) :
    lamU p U (C r) = (qGm p).app U.1 r := by
  letI : Algebra k Γ(Z, U.1) := (algHomU p U.2).toAlgebra
  exact lamEquiv_C p U.2 (fromSpec_comp_p p U.2) r

private theorem lamU_T (U : Z.affineOpens) : lamU p U (T 1) = coordU p U.1 := by
  letI : Algebra k Γ(Z, U.1) := (algHomU p U.2).toAlgebra
  exact lamEquiv_T p U.2 (fromSpec_comp_p p U.2)

private theorem app_map_apply' {X S : Scheme.{u}} (q : X ⟶ S) {U D : S.Opens} (h : D ≤ U) (c : Γ(S, U)) :
    q.app D (S.presheaf.map (homOfLE h).op c) =
      X.presheaf.map (homOfLE (q.preimage_mono h)).op (q.app U c) :=
  (ConcreteCategory.congr_hom (Scheme.Hom.naturality q (homOfLE h).op) c)

/-- Restriction of Laurent polynomials. -/
private noncomputable abbrev lres {U V : Z.Opens} (h : V ≤ U) :
    Γ(Z, U)[T;T⁻¹] →+* Γ(Z, V)[T;T⁻¹] :=
  AddMonoidAlgebra.mapRingHom ℤ (Z.presheaf.map (homOfLE h).op).hom

private theorem lres_C {U V : Z.Opens} (h : V ≤ U) (a : Γ(Z, U)) :
    lres h (C a) = C ((Z.presheaf.map (homOfLE h).op).hom a) := by
  have e1 : (C a : Γ(Z, U)[T;T⁻¹]) = AddMonoidAlgebra.single 0 a := by
    rw [single_eq_C_mul_T]; simp
  have e2 : (C ((Z.presheaf.map (homOfLE h).op).hom a) : Γ(Z, V)[T;T⁻¹]) =
      AddMonoidAlgebra.single 0 ((Z.presheaf.map (homOfLE h).op).hom a) := by
    rw [single_eq_C_mul_T]; simp
  rw [e1, e2]
  exact AddMonoidAlgebra.mapRingHom_single _ _ _

private theorem lres_T {U V : Z.Opens} (h : V ≤ U) : lres h (T 1) = T 1 := by
  have e1 : (T 1 : Γ(Z, U)[T;T⁻¹]) = AddMonoidAlgebra.single 1 1 := rfl
  have e2 : (T 1 : Γ(Z, V)[T;T⁻¹]) = AddMonoidAlgebra.single 1 1 := rfl
  rw [e1, e2, AddMonoidAlgebra.mapRingHom_single, map_one]

private theorem lamU_natural {U V : Z.affineOpens} (h : V.1 ≤ U.1) (x : Γ(Z, U.1)[T;T⁻¹]) :
    lamU p V (lres h x) =
      (prodGm p).presheaf.map (homOfLE ((qGm p).preimage_mono h)).op (lamU p U x) := by
  have key : (lamU p V : _ →+* _).comp (lres h : _ →+* _) =
      ((prodGm p).presheaf.map (homOfLE ((qGm p).preimage_mono h)).op).hom.comp
        (lamU p U : _ →+* _) := by
    apply laurent_ringHom_ext
    · intro a
      show lamU p V (lres h (C a)) = ((prodGm p).presheaf.map (homOfLE ((qGm p).preimage_mono h)).op)
        (lamU p U (C a))
      rw [lres_C, lamU_C, lamU_C]
      exact app_map_apply' (qGm p) h a
    · show lamU p V (lres h (T 1)) = ((prodGm p).presheaf.map (homOfLE ((qGm p).preimage_mono h)).op)
        (lamU p U (T 1))
      rw [lres_T, lamU_T, lamU_T]
      show _ = ((prodGm p).presheaf.map (homOfLE ((qGm p).preimage_mono h)).op)
        ((prodGm p).presheaf.map (homOfLE (le_top : qGm p ⁻¹ᵁ U.1 ≤ ⊤)).op (coordGm p))
      rw [← CommRingCat.comp_apply, ← Functor.map_comp]
      rfl
  exact RingHom.congr_fun key x

end Natural

section Rees

variable {Z : Scheme.{u}} (K : Z.IdealSheafData) (d : ℕ)

private theorem wsi_eq_top_of_nonpos (e : ℤ) (he : e ≤ 0) : weightedSectionIdeal K d e = ⊤ := by
  have hn : e.toNat = 0 := by omega
  rw [eq_top_iff]
  unfold weightedSectionIdeal
  rw [Scheme.IdealSheafData.le_ofIdeals_iff, Scheme.IdealSheafData.ideal_top]
  intro U
  show (⊤ : Ideal Γ(Z, U)) ≤ _
  rw [top_le_iff, Ideal.eq_top_iff_one]
  refine Ideal.subset_span ⟨Polynomial.X - Polynomial.C 1, Polynomial.monic_X_sub_C 1, by simp,
    fun i => ?_⟩
  have : (K ^ e.toNat).ideal U = ⊤ := by
    rw [Scheme.IdealSheafData.ideal_pow, hn]; simp
  rw [this, Ideal.top_pow]; trivial

private theorem mem_W_iff (U : Z.affineOpens) (f : Γ(Z, U.1)[T;T⁻¹]) :
    f ∈ weightedReesAlgebra K d U ↔ ∀ e : ℤ, f.coeff (-e) ∈ (weightedSectionIdeal K d e).ideal U :=
  Iff.rfl

private theorem W_mul {U : Z.affineOpens} {f g : Γ(Z, U.1)[T;T⁻¹]} (hf : f ∈ weightedReesAlgebra K d U)
    (hg : g ∈ weightedReesAlgebra K d U) : f * g ∈ weightedReesAlgebra K d U := by
  rw [mem_W_iff] at hf hg ⊢
  intro e
  rw [AddMonoidAlgebra.coeff_mul]
  refine Ideal.sum_mem _ fun m₁ _ => Ideal.sum_mem _ fun m₂ _ => ?_
  show (if m₁ + m₂ = -e then f.coeff m₁ * g.coeff m₂ else 0) ∈ _
  split_ifs with h
  · have h1 : f.coeff m₁ ∈ (weightedSectionIdeal K d (-m₁)).ideal U := by simpa using hf (-m₁)
    have h2 : g.coeff m₂ ∈ (weightedSectionIdeal K d (-m₂)).ideal U := by simpa using hg (-m₂)
    have h3 := (weightedSectionIdeal_mul_le_and_antitone K d).1 (-m₁) (-m₂) U
    have h4 : (-m₁) + (-m₂) = e := by omega
    rw [h4] at h3
    exact h3 (Ideal.mul_mem_mul h1 h2)
  · exact zero_mem _

private theorem W_one (U : Z.affineOpens) : (1 : Γ(Z, U.1)[T;T⁻¹]) ∈ weightedReesAlgebra K d U := by
  rw [mem_W_iff]
  intro e
  have h : (1 : Γ(Z, U.1)[T;T⁻¹]) = AddMonoidAlgebra.single 0 1 := rfl
  rw [h, AddMonoidAlgebra.coeff_single_apply]
  split_ifs with h0
  · have : e = 0 := by omega
    subst this
    rw [wsi_eq_top_of_nonpos K d 0 le_rfl, Scheme.IdealSheafData.ideal_top]; trivial
  · exact zero_mem _

/-- The Rees algebra over an affine open, as a subalgebra. -/
private noncomputable abbrev reesAlg (U : Z.affineOpens) : Subalgebra Γ(Z, U.1) Γ(Z, U.1)[T;T⁻¹] :=
  Algebra.adjoin Γ(Z, U.1) (weightedReesAlgebra K d U : Set Γ(Z, U.1)[T;T⁻¹])

private theorem mem_reesAlg_iff (U : Z.affineOpens) (f : Γ(Z, U.1)[T;T⁻¹]) :
    f ∈ reesAlg K d U ↔ f ∈ weightedReesAlgebra K d U := by
  refine ⟨fun hf => ?_, fun hf => Algebra.subset_adjoin hf⟩
  let SA : Subalgebra Γ(Z, U.1) Γ(Z, U.1)[T;T⁻¹] :=
    { carrier := weightedReesAlgebra K d U
      mul_mem' := fun {a b} ha hb => W_mul K d ha hb
      add_mem' := fun {a b} ha hb => (weightedReesAlgebra K d U).add_mem ha hb
      zero_mem' := (weightedReesAlgebra K d U).zero_mem
      algebraMap_mem' := fun r => by
        have : algebraMap Γ(Z, U.1) Γ(Z, U.1)[T;T⁻¹] r = r • (1 : Γ(Z, U.1)[T;T⁻¹]) := by
          rw [Algebra.smul_def, mul_one]
        rw [this]
        exact (weightedReesAlgebra K d U).smul_mem r (W_one K d U) }
  exact (Algebra.adjoin_le (show (weightedReesAlgebra K d U : Set Γ(Z, U.1)[T;T⁻¹]) ⊆ SA from
    fun a ha => ha)) hf

private theorem lres_coeff {U V : Z.Opens} (h : V ≤ U) (f : Γ(Z, U)[T;T⁻¹]) (n : ℤ) :
    (lres h f).coeff n = (Z.presheaf.map (homOfLE h).op).hom (f.coeff n) := by
  simp

private theorem lres_mem_W {U V : Z.affineOpens} (h : V.1 ≤ U.1) {f : Γ(Z, U.1)[T;T⁻¹]}
    (hf : f ∈ weightedReesAlgebra K d U) : lres h f ∈ weightedReesAlgebra K d V := by
  rw [mem_W_iff] at hf ⊢
  intro e
  rw [lres_coeff]
  exact (weightedSectionIdeal K d e).ideal_le_comap_ideal h (hf e)

/-- Membership in the Rees algebra can be tested on a cover by basic opens. -/
private theorem mem_W_of_locally {U : Z.affineOpens} {z : Γ(Z, U.1)[T;T⁻¹]}
    (H : ∀ y ∈ U.1, ∃ g : Γ(Z, U.1), y ∈ Z.basicOpen g ∧
      lres (Z.basicOpen_le g) z ∈ weightedReesAlgebra K d (Z.affineBasicOpen g)) :
    z ∈ weightedReesAlgebra K d U := by
  rw [mem_W_iff]
  intro e
  refine Scheme.IdealSheafData.mem_of_forall_mem_basicOpen (S := fun _ => True)
    (J := fun U => (weightedSectionIdeal K d e).ideal U) (fun _ _ _ => trivial)
    (fun U V h _ _ => (weightedSectionIdeal K d e).map_ideal h) (V := U) trivial _ ?_
  intro y hy
  obtain ⟨g, hyg, hg⟩ := H y hy
  refine ⟨g, hyg, ?_⟩
  have := hg e
  have h2 := lres_coeff (Z.basicOpen_le g) z (-e)
  exact h2 ▸ this

private theorem ideal_loc {U : Z.affineOpens} (I : Z.IdealSheafData) (g : Γ(Z, U.1))
    {x : Γ(Z, Z.basicOpen g)} (hx : x ∈ I.ideal (Z.affineBasicOpen g)) :
    ∃ (m : ℕ) (i : Γ(Z, U.1)), i ∈ I.ideal U ∧
      (Z.presheaf.map (homOfLE (Z.basicOpen_le g)).op).hom g ^ m * x =
        (Z.presheaf.map (homOfLE (Z.basicOpen_le g)).op).hom i := by
  letI : Algebra Γ(Z, U.1) Γ(Z, Z.basicOpen g) :=
    (Z.presheaf.map (homOfLE (Z.basicOpen_le g)).op).hom.toAlgebra
  haveI := U.2.isLocalization_basicOpen g
  rw [← I.map_ideal_basicOpen U g] at hx
  obtain ⟨⟨⟨i, hi⟩, ⟨_, m, rfl⟩⟩, h⟩ :=
    (IsLocalization.mem_map_algebraMap_iff (Submonoid.powers g) Γ(Z, Z.basicOpen g)).1 hx
  refine ⟨m, i, hi, ?_⟩
  simp only [map_pow] at h
  rw [mul_comm]
  exact h

private theorem exists_pow_mul_W {U : Z.affineOpens} (g : Γ(Z, U.1)) {f : Γ(Z, Z.basicOpen g)[T;T⁻¹]}
    (hf : f ∈ weightedReesAlgebra K d (Z.affineBasicOpen g)) :
    ∃ (m : ℕ) (w : Γ(Z, U.1)[T;T⁻¹]), w ∈ weightedReesAlgebra K d U ∧
      (C ((Z.presheaf.map (homOfLE (Z.basicOpen_le g)).op).hom g)) ^ m * f =
        lres (Z.basicOpen_le g) w := by
  classical
  set G : Γ(Z, Z.basicOpen g)[T;T⁻¹] :=
    C ((Z.presheaf.map (homOfLE (Z.basicOpen_le g)).op).hom g) with hG
  let Q : ℕ → Γ(Z, Z.basicOpen g)[T;T⁻¹] → Prop := fun m f =>
    ∃ w : Γ(Z, U.1)[T;T⁻¹], w ∈ weightedReesAlgebra K d U ∧ G ^ m * f = lres (Z.basicOpen_le g) w
  have Qsucc : ∀ m f, Q m f → Q (m + 1) f := by
    rintro m f ⟨w, hw, h⟩
    refine ⟨C g * w, ?_, ?_⟩
    · have : (C g * w : Γ(Z, U.1)[T;T⁻¹]) = g • w := by
        rw [Algebra.smul_def]; rfl
      rw [this]; exact (weightedReesAlgebra K d U).smul_mem g hw
    · rw [map_mul, lres_C, ← hG, pow_succ, mul_comm (G ^ m) G, mul_assoc, h]
  have Qmono : ∀ m f, Q m f → ∀ m', m ≤ m' → Q m' f := by
    intro m f h m' hm
    induction m', hm using Nat.le_induction with
    | base => exact h
    | succ n _ ih => exact Qsucc _ _ ih
  have Qadd : ∀ m f f', Q m f → Q m f' → Q m (f + f') := by
    rintro m f f' ⟨w, hw, h⟩ ⟨w', hw', h'⟩
    exact ⟨w + w', (weightedReesAlgebra K d U).add_mem hw hw', by rw [mul_add, h, h', map_add]⟩
  let P : Γ(Z, Z.basicOpen g)[T;T⁻¹] → Prop := fun f => ∃ m, Q m f
  have Padd : ∀ f f', P f → P f' → P (f + f') := by
    rintro f f' ⟨m, h⟩ ⟨m', h'⟩
    exact ⟨max m m', Qadd _ _ _ (Qmono _ _ h _ (le_max_left _ _)) (Qmono _ _ h' _ (le_max_right _ _))⟩
  have P0 : P 0 := ⟨0, 0, (weightedReesAlgebra K d U).zero_mem, by simp⟩
  have Pmon : ∀ (n : ℤ) (x : Γ(Z, Z.basicOpen g)),
      x ∈ (weightedSectionIdeal K d (-n)).ideal (Z.affineBasicOpen g) →
      P (AddMonoidAlgebra.single n x) := by
    intro n x hx
    obtain ⟨m, i, hi, h⟩ := ideal_loc (weightedSectionIdeal K d (-n)) g hx
    refine ⟨m, AddMonoidAlgebra.single n i, ?_, ?_⟩
    · rw [mem_W_iff]
      intro e
      rw [AddMonoidAlgebra.coeff_single_apply]
      split_ifs with h0
      · have : -n = e := by omega
        rw [← this]; exact hi
      · exact zero_mem _
    · have e2 : G ^ m = AddMonoidAlgebra.single 0
          (((Z.presheaf.map (homOfLE (Z.basicOpen_le g)).op).hom g) ^ m) := by
        rw [hG, ← map_pow, single_eq_C_mul_T]; simp
      rw [e2, AddMonoidAlgebra.single_mul_single, zero_add]
      show _ = AddMonoidAlgebra.mapRingHom ℤ (Z.presheaf.map (homOfLE (Z.basicOpen_le g)).op).hom
        (AddMonoidAlgebra.single n i)
      rw [AddMonoidAlgebra.mapRingHom_single, ← h]
  have hsum : f = ∑ n ∈ f.coeff.support, AddMonoidAlgebra.single n (f.coeff n) :=
    (AddMonoidAlgebra.sum_single f).symm
  have hP : P f := by
    rw [hsum]
    refine Finset.sum_induction _ P Padd P0 (fun n _ => ?_)
    have h1 := hf (-n)
    rw [neg_neg] at h1
    exact Pmon n _ h1
  obtain ⟨m, hm⟩ := hP
  exact ⟨m, hm⟩

end Rees

section Sheaf

variable {k : Type u} [Field k] {Z : Scheme.{u}} (p : Z ⟶ Spec (.of k))
  (K : Z.IdealSheafData) (d : ℕ)

/-- The ambient sheaf `q_* 𝒪_{Z × 𝔾ₘ}`. -/
private noncomputable abbrev ambF : TopCat.Presheaf CommRingCat.{u} Z :=
  (TopCat.Presheaf.pushforward CommRingCat (qGm p).base).obj (prodGm p).presheaf

/-- The structure map `𝒪_Z → q_* 𝒪_{Z × 𝔾ₘ}`. -/
private noncomputable abbrev ambι : Z.presheaf ⟶ ambF p := (qGm p).c

/-- Restriction of sections of `q_* 𝒪`. -/
private noncomputable abbrev rstQ {U V : Z.Opens} (h : U ≤ V) :
    Γ(prodGm p, qGm p ⁻¹ᵁ V) →+* Γ(prodGm p, qGm p ⁻¹ᵁ U) :=
  ((prodGm p).presheaf.map (homOfLE ((qGm p).preimage_mono h)).op).hom

private theorem rstQ_comp {U V W : Z.Opens} (h1 : U ≤ V) (h2 : V ≤ W) (x : Γ(prodGm p, qGm p ⁻¹ᵁ W)) :
    rstQ p h1 (rstQ p h2 x) = rstQ p (h1.trans h2) x := by
  show ((prodGm p).presheaf.map (homOfLE ((qGm p).preimage_mono h1)).op)
    ((prodGm p).presheaf.map (homOfLE ((qGm p).preimage_mono h2)).op x) = _
  rw [← CommRingCat.comp_apply, ← Functor.map_comp]
  rfl

/-- The sections of the Rees algebra over an arbitrary open, inside `q_* 𝒪_{Z × 𝔾ₘ}`. -/
private noncomputable def carrierS (V : Z.Opens) : Subring Γ(prodGm p, qGm p ⁻¹ᵁ V) :=
  ⨅ (U : Z.affineOpens) (h : U.1 ≤ V),
    (reesAlg K d U).toSubring.comap
      (((lamU p U).symm : Γ(prodGm p, qGm p ⁻¹ᵁ U.1) ≃+* Γ(Z, U.1)[T;T⁻¹]).toRingHom.comp
        (rstQ p h))

private theorem mem_carrierS_iff {V : Z.Opens} {x : Γ(prodGm p, qGm p ⁻¹ᵁ V)} :
    x ∈ carrierS p K d V ↔
      ∀ (U : Z.affineOpens) (h : U.1 ≤ V), (lamU p U).symm (rstQ p h x) ∈ reesAlg K d U := by
  simp only [carrierS, Subring.mem_iInf]
  rfl

private theorem rstQ_refl {V : Z.Opens} (x : Γ(prodGm p, qGm p ⁻¹ᵁ V)) : rstQ p (le_refl V) x = x := by
  show ((prodGm p).presheaf.map (homOfLE ((qGm p).preimage_mono (le_refl V))).op) x = x
  have : (prodGm p).presheaf.map (homOfLE ((qGm p).preimage_mono (le_refl V))).op = 𝟙 _ :=
    (prodGm p).presheaf.map_id _
  rw [this]; rfl

private theorem lamU_symm_natural {U V : Z.affineOpens} (h : V.1 ≤ U.1) (x : Γ(prodGm p, qGm p ⁻¹ᵁ U.1)) :
    (lamU p V).symm (rstQ p h x) = lres h ((lamU p U).symm x) := by
  apply (lamU p V).injective
  rw [RingEquiv.apply_symm_apply, lamU_natural, RingEquiv.apply_symm_apply]

private theorem mem_carrierS_affine {U : Z.affineOpens} {x : Γ(prodGm p, qGm p ⁻¹ᵁ U.1)} :
    x ∈ carrierS p K d U.1 ↔ (lamU p U).symm x ∈ reesAlg K d U := by
  rw [mem_carrierS_iff]
  constructor
  · intro H
    have := H U le_rfl
    rwa [rstQ_refl] at this
  · intro H W h
    rw [lamU_symm_natural, mem_reesAlg_iff]
    exact lres_mem_W K d h ((mem_reesAlg_iff K d _ _).1 H)

/-- The sheaf of subalgebras `𝒜(K^{1/d})` of `q_* 𝒪_{Z × 𝔾ₘ}`. -/
private noncomputable def reesLocal : MMP.Mori.LocalSubalgebra (ambF p) (ambι p) where
  carrier := carrierS p K d
  algebraMap_mem {V} r := by
    rw [mem_carrierS_iff]
    intro U h
    show (lamU p U).symm (rstQ p h ((qGm p).app V r)) ∈ _
    have e1 : rstQ p h ((qGm p).app V r) =
        (qGm p).app U.1 ((Z.presheaf.map (homOfLE h).op).hom r) :=
      (app_map_apply' (qGm p) h r).symm
    have e2 : ∀ r' : Γ(Z, U.1), (lamU p U).symm ((qGm p).app U.1 r') = C r' :=
      fun r' => (RingEquiv.symm_apply_eq _).2 (lamU_C p U r').symm
    rw [e1, e2]
    exact Subalgebra.algebraMap_mem _ _
  map_mem {U V} i {x} hx := by
    rw [mem_carrierS_iff] at hx ⊢
    intro W h
    have := hx W (h.trans (leOfHom i))
    rw [← rstQ_comp p h (leOfHom i)] at this
    exact this
  mem_of_locally {V} {x} hx := by
    rw [mem_carrierS_iff]
    intro U hUV
    rw [mem_reesAlg_iff]
    apply mem_W_of_locally
    intro y hy
    obtain ⟨V', i, hyV', hx'⟩ := hx y (hUV hy)
    obtain ⟨g, hgV', hyg⟩ := U.2.exists_basicOpen_le (V := V') ⟨y, hyV'⟩ hy
    refine ⟨g, hyg, ?_⟩
    have hDU : (Z.affineBasicOpen g).1 ≤ U.1 := Z.basicOpen_le g
    have hx'' : rstQ p (leOfHom i) x ∈ carrierS p K d V' := hx'
    have hgV'' : (Z.affineBasicOpen g).1 ≤ V' := hgV'
    have h1 := (mem_carrierS_iff p K d).1 hx'' (Z.affineBasicOpen g) hgV''
    have h2 := lamU_symm_natural p hDU (rstQ p hUV x)
    rw [rstQ_comp] at h2
    have h3 : (rstQ p hgV'' (rstQ p (leOfHom i) x)) = rstQ p (hDU.trans hUV) x := by
      rw [rstQ_comp]
    rw [h3] at h1
    rw [h2] at h1
    exact (mem_reesAlg_iff K d _ _).1 h1

private instance isAffineHom_qGm : IsAffineHom (qGm p) :=
  MorphismProperty.IsStableUnderBaseChange.of_isPullback (P := @IsAffineHom)
    (IsPullback.of_hasPullback p (gmHom k)).flip inferInstance

private theorem isSheaf_ambF : (ambF p).IsSheaf :=
  ((TopCat.Sheaf.pushforward CommRingCat (qGm p).base).obj (prodGm p).sheaf).2

private theorem exists_pow_mul_eq_of_res_eq' {X : Scheme.{u}} {V : X.Opens} (hV : IsAffineOpen V)
    {g : Γ(X, V)} {D : X.Opens} (hD : D = X.basicOpen g) (hDV : D ≤ V) {b₁ b₂ : Γ(X, V)}
    (h : X.presheaf.map (homOfLE hDV).op b₁ = X.presheaf.map (homOfLE hDV).op b₂) :
    ∃ m : ℕ, g ^ m * b₁ = g ^ m * b₂ := by
  subst hD
  letI := (X.presheaf.map (homOfLE hDV).op).hom.toAlgebra
  haveI := hV.isLocalization_basicOpen g
  obtain ⟨⟨_, m, rfl⟩, hm⟩ := IsLocalization.exists_of_eq (M := Submonoid.powers g)
    (S := Γ(X, X.basicOpen g)) (x := b₁) (y := b₂) h
  exact ⟨m, hm⟩

private theorem carrierS_surj (U : Z.affineOpens) (g : Γ(Z, U.1))
    (y : Γ(prodGm p, qGm p ⁻¹ᵁ Z.basicOpen g)) (hy : y ∈ carrierS p K d (Z.basicOpen g)) :
    ∃ (m : ℕ) (x : Γ(prodGm p, qGm p ⁻¹ᵁ U.1)), x ∈ carrierS p K d U.1 ∧
      (qGm p).app (Z.basicOpen g) ((Z.presheaf.map (homOfLE (Z.basicOpen_le g)).op).hom (g ^ m)) *
        y = rstQ p (Z.basicOpen_le g) x := by
  let Dr : Z.affineOpens := ⟨Z.basicOpen g, U.2.basicOpen g⟩
  have hz : (lamU p Dr).symm y ∈ weightedReesAlgebra K d Dr :=
    (mem_reesAlg_iff K d _ _).1 ((mem_carrierS_affine p K d (U := Dr)).1 hy)
  obtain ⟨m, w, hw, hwz⟩ := exists_pow_mul_W K d g hz
  refine ⟨m, lamU p U w, (mem_carrierS_affine p K d (U := U)).2 ?_, ?_⟩
  · rw [RingEquiv.symm_apply_apply]; exact (mem_reesAlg_iff K d _ _).2 hw
  · apply (lamU p Dr).symm.injective
    have e2 : ∀ r' : Γ(Z, Z.basicOpen g),
        (lamU p Dr).symm ((qGm p).app (Z.basicOpen g) r') = C r' :=
      fun r' => (RingEquiv.symm_apply_eq _).2 (lamU_C p Dr r').symm
    have h1 := lamU_symm_natural p (U := U) (V := Dr) (Z.basicOpen_le g) (lamU p U w)
    rw [RingEquiv.symm_apply_apply] at h1
    refine Eq.trans ?_ (hwz.trans h1.symm)
    rw [map_mul, e2, map_pow, map_pow]

private theorem isQuasicoherent_reesLocal :
    (((reesLocal p K d).algebraSheaf (isSheaf_ambF p)).IsQuasicoherent) := by
  refine MMP.Mori.LocalSubalgebra.isQuasicoherent_algebraSheaf _ _ ?_
  intro U hU r
  letI := (reesLocal p K d).moduleSections U
  letI := (reesLocal p K d).moduleOfLE (Z.basicOpen_le r)
  have hsmul : ∀ (c : Γ(Z, U)) (y : (reesLocal p K d).carrier (Z.basicOpen r)),
      @Eq Γ(prodGm p, qGm p ⁻¹ᵁ Z.basicOpen r)
        (c • y : (reesLocal p K d).carrier (Z.basicOpen r)).1
        ((qGm p).app (Z.basicOpen r) ((Z.presheaf.map (homOfLE (Z.basicOpen_le r)).op).hom c) *
          @id Γ(prodGm p, qGm p ⁻¹ᵁ Z.basicOpen r) y.1) := fun c y => rfl
  have hsmul' : ∀ (c : Γ(Z, U)) (y : (reesLocal p K d).carrier U),
      @Eq Γ(prodGm p, qGm p ⁻¹ᵁ U) (c • y : (reesLocal p K d).carrier U).1
        ((qGm p).app U c * @id Γ(prodGm p, qGm p ⁻¹ᵁ U) y.1) := fun c y => rfl
  have hres : ∀ x : (reesLocal p K d).carrier U,
      (((reesLocal p K d).restrictₗ (Z.basicOpen_le r) x : (reesLocal p K d).carrier _).1 :
        Γ(prodGm p, qGm p ⁻¹ᵁ Z.basicOpen r)) =
          rstQ p (Z.basicOpen_le r) (x.1 : Γ(prodGm p, qGm p ⁻¹ᵁ U)) :=
    fun x => rfl
  refine ⟨fun x => ?_, fun y => ?_, fun {x₁ x₂} h => ?_⟩
  · rw [Module.End.isUnit_iff]
    obtain ⟨_, n, rfl⟩ := x
    have hu : IsUnit ((Z.presheaf.map (homOfLE (Z.basicOpen_le r)).op).hom (r ^ n)) := by
      rw [map_pow]; exact (RingedSpace.isUnit_res_basicOpen Z.toRingedSpace r).pow n
    obtain ⟨u, hu0⟩ := hu.map ((reesLocal p K d).algebraMap (Z.basicOpen r))
    convert (Units.mulLeft u).bijective using 1
    ext y
    show @Eq Γ(prodGm p, qGm p ⁻¹ᵁ Z.basicOpen r)
      ((r ^ n : Γ(Z, U)) • y : (reesLocal p K d).carrier (Z.basicOpen r)).1
      ((u : (reesLocal p K d).carrier (Z.basicOpen r)) * y).1
    rw [hsmul, hu0]
    rfl
  · obtain ⟨m, x, hx, hxy⟩ := carrierS_surj p K d ⟨U, hU⟩ r y.1 y.2
    refine ⟨(⟨x, hx⟩, ⟨r ^ m, m, rfl⟩), Subtype.ext ?_⟩
    show @Eq Γ(prodGm p, qGm p ⁻¹ᵁ Z.basicOpen r)
      ((r ^ m : Γ(Z, U)) • y : (reesLocal p K d).carrier (Z.basicOpen r)).1
      (rstQ p (Z.basicOpen_le r) x)
    rw [hsmul]
    exact hxy
  · have h' : rstQ p (Z.basicOpen_le r) x₁.1 = rstQ p (Z.basicOpen_le r) x₂.1 := by
      have := congrArg Subtype.val h
      rwa [hres, hres] at this
    have hV : IsAffineOpen (qGm p ⁻¹ᵁ U) := hU.preimage (qGm p)
    have hD : qGm p ⁻¹ᵁ Z.basicOpen r = (prodGm p).basicOpen ((qGm p).app U r) :=
      Scheme.preimage_basicOpen _ r
    obtain ⟨m, hm⟩ := exists_pow_mul_eq_of_res_eq' hV hD ((qGm p).preimage_mono
      (Z.basicOpen_le r)) h'
    refine ⟨⟨r ^ m, m, rfl⟩, Subtype.ext ?_⟩
    show @Eq Γ(prodGm p, qGm p ⁻¹ᵁ U) ((r ^ m : Γ(Z, U)) • x₁ : (reesLocal p K d).carrier U).1
      ((r ^ m : Γ(Z, U)) • x₂ : (reesLocal p K d).carrier U).1
    rw [hsmul', hsmul', map_pow]
    exact hm

end Sheaf

section SpecY

open Stacks.RelativeSpec

variable {k : Type u} [Field k] {Z : Scheme.{u}} (p : Z ⟶ Spec (.of k))
  (K : Z.IdealSheafData) (d : ℕ)

/-- The relative spectrum situation of the Rees algebra. -/
private noncomputable abbrev rsit : RelativeSpecSituation.{u} where
  base := Z
  algebra := (reesLocal p K d).algebraSheaf (isSheaf_ambF p)
  isQuasicoherent := isQuasicoherent_reesLocal p K d

/-- The scheme `Spec_Z A(K^{1/d})`. -/
private noncomputable abbrev ySch : Scheme.{u} := (gluedSpectrum (rsit p K d)).scheme

/-- The structure morphism `Spec_Z A(K^{1/d}) ⟶ Z`. -/
private noncomputable abbrev yπ : ySch p K d ⟶ Z := (gluedSpectrum (rsit p K d)).toBase

private instance : IsAffineHom (yπ p K d) := isAffineHom_toBase (rsit p K d)

/-- The comparison `𝒜(V) → Γ(Y, π⁻¹ V)`. -/
private noncomputable abbrev θV (V : Z.Opens) :
    (Under.right (rsit p K d).algebra).obj.obj (op V) ⟶ Γ(ySch p K d, yπ p K d ⁻¹ᵁ V) :=
  (Under.Hom.right (universalAlgebraMap (rsit p K d))).app (op V)

private instance isIso_θV (U : Z.affineOpens) : IsIso (θV p K d U.1) :=
  isIso_universalAlgebraMap_app (rsit p K d) U

private theorem θV_bijective (U : Z.affineOpens) : Function.Bijective (θV p K d U.1).hom :=
  ConcreteCategory.bijective_of_isIso (θV p K d U.1)

/-- `A(U)`, the subalgebra of `Γ(U)[T;T⁻¹]`, as the ring of sections of the algebra sheaf. -/
private noncomputable def reesEquiv (U : Z.affineOpens) :
    ↥(reesAlg K d U) ≃+* ↥(carrierS p K d U.1) where
  toFun x := ⟨lamU p U x.1, (mem_carrierS_affine p K d).2 (by simpa using x.2)⟩
  invFun y := ⟨(lamU p U).symm y.1, (mem_carrierS_affine p K d).1 y.2⟩
  left_inv x := Subtype.ext (by simp)
  right_inv y := Subtype.ext (by simp)
  map_mul' x y := Subtype.ext (map_mul _ _ _)
  map_add' x y := Subtype.ext (map_add _ _ _)

/-- The ring isomorphism `A(U) ≃ Γ(Y, π⁻¹ U)`. -/
private noncomputable def θA (U : Z.affineOpens) : ↥(reesAlg K d U) ≃+* Γ(ySch p K d, yπ p K d ⁻¹ᵁ U.1) :=
  (reesEquiv p K d U).trans
    (RingEquiv.ofBijective (θV p K d U.1).hom (θV_bijective p K d U))

private theorem θA_algebraMap (U : Z.affineOpens) (r : Γ(Z, U.1)) :
    θA p K d U (algebraMap Γ(Z, U.1) (reesAlg K d U) r) = (yπ p K d).app U.1 r := by
  rw [toBase_app]
  show (θV p K d U.1).hom (reesEquiv p K d U (algebraMap Γ(Z, U.1) (reesAlg K d U) r)) =
    (θV p K d U.1).hom ((reesLocal p K d).algebraMap U.1 r)
  congr 1
  exact Subtype.ext (lamU_C p U r)

/-- The affine open `π⁻¹ U`. -/
private theorem isAffineOpen_yπ (U : Z.affineOpens) : IsAffineOpen (yπ p K d ⁻¹ᵁ U.1) :=
  U.2.preimage (yπ p K d)

/-- The chart `π⁻¹ U ≅ Spec A(U)`. -/
private noncomputable def jU (U : Z.affineOpens) :
    (yπ p K d ⁻¹ᵁ U.1).toScheme ⟶ Spec (.of (reesAlg K d U)) :=
  (isAffineOpen_yπ p K d U).isoSpec.hom ≫
    Spec.map (CommRingCat.ofHom (θA p K d U).toRingHom)

private instance isIso_jU (U : Z.affineOpens) : IsIso (jU p K d U) := by
  unfold jU
  haveI : IsIso (CommRingCat.ofHom (θA p K d U).toRingHom) :=
    (RingEquiv.toCommRingCatIso (θA p K d U)).isIso_hom
  infer_instance

private theorem jU_comp (U : Z.affineOpens) :
    yπ p K d ∣_ U.1 ≫ U.2.isoSpec.hom = jU p K d U ≫
      Spec.map (CommRingCat.ofHom (algebraMap Γ(Z, U.1) (reesAlg K d U))) := by
  haveI := U.2.isOpenImmersion_fromSpec
  have hV := isAffineOpen_yπ p K d U
  rw [← cancel_mono U.2.fromSpec]
  have hι : ∀ {X : Scheme.{u}} (W : X.Opens) (hW : IsAffineOpen W),
      hW.isoSpec.hom ≫ hW.fromSpec = W.ι := by
    intro X W hW
    rw [← IsAffineOpen.isoSpec_inv_ι]; simp
  have hring : CommRingCat.ofHom (algebraMap Γ(Z, U.1) (reesAlg K d U)) ≫
      CommRingCat.ofHom (θA p K d U).toRingHom =
        (yπ p K d).appLE U.1 (yπ p K d ⁻¹ᵁ U.1) le_rfl := by
    ext r
    rw [Scheme.Hom.appLE_eq_app]
    exact θA_algebraMap p K d U r
  calc (yπ p K d ∣_ U.1 ≫ U.2.isoSpec.hom) ≫ U.2.fromSpec
      = yπ p K d ∣_ U.1 ≫ U.1.ι := by rw [Category.assoc, hι U.1 U.2]
    _ = (yπ p K d ⁻¹ᵁ U.1).ι ≫ yπ p K d := morphismRestrict_ι _ _
    _ = hV.isoSpec.hom ≫ hV.fromSpec ≫ yπ p K d := by rw [← Category.assoc, hι _ hV]
    _ = hV.isoSpec.hom ≫ Spec.map ((yπ p K d).appLE U.1 (yπ p K d ⁻¹ᵁ U.1) le_rfl) ≫
          U.2.fromSpec := by
        rw [IsAffineOpen.SpecMap_appLE_fromSpec _ U.2 hV le_rfl]
    _ = _ := by
        rw [← hring, Spec.map_comp]
        simp [jU]

private theorem appTop_specMap_inv' {A B : Type u} [CommRing A] [CommRing B] (Φ : A →+* B) (x : A) :
    (Spec.map (CommRingCat.ofHom Φ)).appTop ((Scheme.ΓSpecIso (.of A)).inv x) =
      (Scheme.ΓSpecIso (.of B)).inv (Φ x) := by
  have h := Scheme.ΓSpecIso_naturality (CommRingCat.ofHom Φ)
  have h2 : (Spec.map (CommRingCat.ofHom Φ)).appTop =
      ((Scheme.ΓSpecIso (.of A)).hom ≫ CommRingCat.ofHom Φ) ≫ (Scheme.ΓSpecIso (.of B)).inv :=
    (Iso.eq_comp_inv _).2 h
  rw [h2]
  simp only [ConcreteCategory.comp_apply, Iso.inv_hom_id_apply]
  rfl

private theorem topIso_isoSpec_appTop {X : Scheme.{u}} (V : X.Opens) (hV : IsAffineOpen V) (y : Γ(X, V)) :
    V.topIso.hom (hV.isoSpec.hom.appTop ((Scheme.ΓSpecIso Γ(X, V)).inv y)) = y := by
  rw [IsAffineOpen.isoSpec_hom, Scheme.Opens.toSpecΓ_appTop, ConcreteCategory.comp_apply]
  simp only [Iso.inv_hom_id_apply]

private theorem jU_topIso (U : Z.affineOpens) (x : ↥(reesAlg K d U)) :
    (yπ p K d ⁻¹ᵁ U.1).topIso.hom
      ((jU p K d U).appTop ((Scheme.ΓSpecIso (.of (reesAlg K d U))).inv x)) = θA p K d U x := by
  unfold jU
  rw [Scheme.Hom.comp_appTop, ConcreteCategory.comp_apply,
    appTop_specMap_inv' (θA p K d U).toRingHom x]
  exact topIso_isoSpec_appTop _ (isAffineOpen_yπ p K d U) _

private theorem topIso_ι_appTop {X : Scheme.{u}} (V : X.Opens) (s : Γ(X, ⊤)) :
    V.topIso.hom (V.ι.appTop s) = X.presheaf.map (homOfLE le_top).op s := by
  rw [Scheme.Opens.ι_appTop, Scheme.Opens.topIso_hom]
  erw [← CommRingCat.comp_apply, ← Functor.map_comp]
  rfl

private theorem θV_natural {U V : Z.Opens} (h : V ≤ U) (x : (reesLocal p K d).carrier U) :
    (θV p K d V).hom ((reesLocal p K d).restrict (homOfLE h) x) =
      (ySch p K d).presheaf.map (homOfLE ((yπ p K d).preimage_mono h)).op
        ((θV p K d U).hom x) :=
  ConcreteCategory.congr_hom
    ((Under.Hom.right (universalAlgebraMap (rsit p K d))).naturality (homOfLE h).op) x

private theorem T_mem_W (U : Z.affineOpens) : (T 1 : Γ(Z, U.1)[T;T⁻¹]) ∈ weightedReesAlgebra K d U := by
  rw [mem_W_iff]
  intro e
  have h : (T 1 : Γ(Z, U.1)[T;T⁻¹]) = AddMonoidAlgebra.single 1 1 := rfl
  rw [h, AddMonoidAlgebra.coeff_single_apply]
  split_ifs with h0
  · have : e = -1 := by omega
    subst this
    rw [wsi_eq_top_of_nonpos K d (-1) (by norm_num), Scheme.IdealSheafData.ideal_top]; trivial
  · exact zero_mem _

private theorem coordU_mem (U : Z.affineOpens) : coordU p U.1 ∈ carrierS p K d U.1 := by
  rw [mem_carrierS_affine, ← lamU_T, RingEquiv.symm_apply_apply]
  exact (mem_reesAlg_iff K d U _).2 (T_mem_W K d U)

private theorem rstQ_coordU {W : Z.Opens} (h : W ≤ ⊤) : rstQ p h (coordU p ⊤) = coordU p W := by
  show ((prodGm p).presheaf.map (homOfLE ((qGm p).preimage_mono h)).op)
    ((prodGm p).presheaf.map (homOfLE (le_top : qGm p ⁻¹ᵁ ⊤ ≤ ⊤)).op (coordGm p)) = _
  rw [← CommRingCat.comp_apply, ← Functor.map_comp]
  rfl

private theorem coordU_top_mem : coordU p ⊤ ∈ carrierS p K d ⊤ := by
  rw [mem_carrierS_iff]
  intro W h
  rw [rstQ_coordU]
  exact (mem_carrierS_affine p K d).1 (coordU_mem p K d W)

/-- The global section `s̃` of the relative spectrum. -/
private noncomputable def sY : Γ(ySch p K d, ⊤) :=
  (θV p K d ⊤).hom ⟨coordU p ⊤, coordU_top_mem p K d⟩

private theorem sY_spec (U : Z.affineOpens) :
    ∃ x : ↥(reesAlg K d U), (x : Γ(Z, U.1)[T;T⁻¹]) = T 1 ∧
      (jU p K d U).appTop ((Scheme.ΓSpecIso (.of (reesAlg K d U))).inv x) =
        (yπ p K d ⁻¹ᵁ U.1).ι.appTop (sY p K d) := by
  refine ⟨⟨T 1, (mem_reesAlg_iff K d U _).2 (T_mem_W K d U)⟩, rfl, ?_⟩
  apply (ConcreteCategory.bijective_of_isIso (yπ p K d ⁻¹ᵁ U.1).topIso.hom).1
  rw [jU_topIso, topIso_ι_appTop]
  have hn := θV_natural p K d (le_top : U.1 ≤ ⊤) ⟨coordU p ⊤, coordU_top_mem p K d⟩
  have hx : (reesLocal p K d).restrict (homOfLE (le_top : U.1 ≤ ⊤))
      ⟨coordU p ⊤, coordU_top_mem p K d⟩ = reesEquiv p K d U ⟨T 1, (mem_reesAlg_iff K d U _).2
        (T_mem_W K d U)⟩ :=
    Subtype.ext (by
      show rstQ p le_top (coordU p ⊤) = lamU p U (T 1)
      rw [lamU_T]; exact rstQ_coordU p le_top)
  show (θV p K d U.1).hom (reesEquiv p K d U _) = _
  rw [← hx, hn]
  rfl

end SpecY

section Graded

variable {R : Type u} [CommRing R] (A : Subalgebra R R[T;T⁻¹])

/-- A subalgebra of the Laurent polynomials is graded if it contains the monomial components of
its elements. -/
private def IsGradedSub : Prop := ∀ x ∈ A, ∀ n : ℤ, (AddMonoidAlgebra.single n (x.coeff n) : R[T;T⁻¹]) ∈ A

/-- The coaction on Laurent polynomials `x ↦ ∑ x_n ⊗ w^{-n}`, with values in `Λ[w;w⁻¹]`. -/
private noncomputable def coactL : R[T;T⁻¹] →+* AddMonoidAlgebra R[T;T⁻¹] ℤ :=
  AddMonoidAlgebra.liftNCRingHom
    ((AddMonoidAlgebra.singleZeroRingHom : R[T;T⁻¹] →+* AddMonoidAlgebra R[T;T⁻¹] ℤ).comp
      (C : R →+* R[T;T⁻¹]))
    { toFun := fun n => AddMonoidAlgebra.single (-(Multiplicative.toAdd n)) (T (Multiplicative.toAdd n))
      map_one' := by simp
      map_mul' := fun a b => by
        simp only [toAdd_mul, AddMonoidAlgebra.single_mul_single, T_add]
        congr 1; ring }
    (fun x y => Commute.all _ _)

private theorem coactL_single (n : ℤ) (r : R) :
    coactL (AddMonoidAlgebra.single n r : R[T;T⁻¹]) =
      AddMonoidAlgebra.single (-n) (AddMonoidAlgebra.single n r : R[T;T⁻¹]) := by
  unfold coactL
  rw [AddMonoidAlgebra.liftNCRingHom_single]
  simp only [RingHom.comp_apply, MonoidHom.coe_mk, OneHom.coe_mk, toAdd_ofAdd]
  show AddMonoidAlgebra.single 0 (C r : R[T;T⁻¹]) * AddMonoidAlgebra.single (-n) (T n) = _
  rw [AddMonoidAlgebra.single_mul_single, zero_add, ← single_eq_C_mul_T]

/-- The ring map `A[w;w⁻¹] → Λ[w;w⁻¹]`. -/
private noncomputable abbrev mapA : AddMonoidAlgebra ↥A ℤ →+* AddMonoidAlgebra R[T;T⁻¹] ℤ :=
  AddMonoidAlgebra.mapRingHom ℤ (A.val : ↥A →+* R[T;T⁻¹])

private theorem mapA_injective : Function.Injective (mapA A) := by
  have := AddMonoidAlgebra.map_injective (M := ℤ) (A.val : ↥A →+* R[T;T⁻¹]).toAddMonoidHom
    Subtype.val_injective
  exact this

private theorem coactL_mem_range (hA : IsGradedSub A) (x : ↥A) : coactL x.1 ∈ (mapA A).range := by
  have hx : x.1 = ∑ n ∈ x.1.coeff.support, AddMonoidAlgebra.single n (x.1.coeff n) :=
    (AddMonoidAlgebra.sum_single x.1).symm
  rw [hx, map_sum]
  refine Subring.sum_mem _ fun n _ => ?_
  rw [coactL_single]
  exact ⟨AddMonoidAlgebra.single (-n) ⟨_, hA x.1 x.2 n⟩, by
    rw [AddMonoidAlgebra.mapRingHom_single]; rfl⟩

/-- The coaction `A → A[w;w⁻¹]`. -/
private noncomputable def mapAEquiv : AddMonoidAlgebra ↥A ℤ ≃+* ↥(mapA A).range :=
  RingEquiv.ofBijective (mapA A).rangeRestrict
    ⟨fun a b h => mapA_injective A (congrArg Subtype.val h), RingHom.rangeRestrict_surjective _⟩

private noncomputable def coactA (hA : IsGradedSub A) : ↥A →+* AddMonoidAlgebra ↥A ℤ :=
  (mapAEquiv A).symm.toRingHom.comp
    ((coactL.comp (A.val : ↥A →+* R[T;T⁻¹])).codRestrict (mapA A).range
      (fun x => coactL_mem_range A hA x))

private theorem mapA_coactA (hA : IsGradedSub A) (x : ↥A) : mapA A (coactA A hA x) = coactL x.1 := by
  have := (mapAEquiv A).apply_symm_apply ⟨coactL x.1, coactL_mem_range A hA x⟩
  exact congrArg Subtype.val this

private theorem coactA_single (hA : IsGradedSub A) (n : ℤ) (r : R)
    (h : (AddMonoidAlgebra.single n r : R[T;T⁻¹]) ∈ A) :
    coactA A hA ⟨AddMonoidAlgebra.single n r, h⟩ =
      AddMonoidAlgebra.single (-n) ⟨AddMonoidAlgebra.single n r, h⟩ := by
  apply mapA_injective A
  rw [mapA_coactA, AddMonoidAlgebra.mapRingHom_single]
  exact coactL_single n r

variable {S : Type u} [CommRing S]

/-- Evaluation `A[w;w⁻¹] → S` at a unit `u`, given `ρ : A → S`. -/
private noncomputable def evalG (ρ : ↥A →+* S) (u : Sˣ) : AddMonoidAlgebra ↥A ℤ →+* S :=
  AddMonoidAlgebra.liftNCRingHom ρ
    ((Units.coeHom S).comp (zpowersHom Sˣ u)) (fun _ _ => Commute.all _ _)

/-- The graded evaluation `ξ : A → S`, `x_e ↦ u^e ρ(x_e)`. -/
private noncomputable def gradedEval (hA : IsGradedSub A) (ρ : ↥A →+* S) (u : Sˣ) : ↥A →+* S :=
  (evalG A ρ u).comp (coactA A hA)

private theorem gradedEval_single (hA : IsGradedSub A) (ρ : ↥A →+* S) (u : Sˣ) (n : ℤ) (r : R)
    (h : (AddMonoidAlgebra.single n r : R[T;T⁻¹]) ∈ A) :
    gradedEval A hA ρ u ⟨AddMonoidAlgebra.single n r, h⟩ =
      ((u ^ (-n) : Sˣ) : S) * ρ ⟨AddMonoidAlgebra.single n r, h⟩ := by
  unfold gradedEval
  rw [RingHom.comp_apply, coactA_single, evalG, AddMonoidAlgebra.liftNCRingHom_single, mul_comm]
  rfl

private theorem ringHom_ext_mono (hA : IsGradedSub A) {f g : ↥A →+* S}
    (h : ∀ (n : ℤ) (r : R) (hm : (AddMonoidAlgebra.single n r : R[T;T⁻¹]) ∈ A),
      f ⟨AddMonoidAlgebra.single n r, hm⟩ = g ⟨AddMonoidAlgebra.single n r, hm⟩) : f = g := by
  ext x
  have hx : x = ∑ n ∈ x.1.coeff.support,
      (⟨AddMonoidAlgebra.single n (x.1.coeff n), hA x.1 x.2 n⟩ : ↥A) := by
    apply Subtype.ext
    rw [AddSubmonoidClass.coe_finset_sum]
    exact (AddMonoidAlgebra.sum_single x.1).symm
  rw [hx, map_sum, map_sum]
  exact Finset.sum_congr rfl fun n _ => h n _ _

end Graded

section ActPrep

open Stacks.RelativeSpec

variable {k : Type u} [Field k] {Z : Scheme.{u}} (p : Z ⟶ Spec (.of k))
  (K : Z.IdealSheafData) (d : ℕ)

private theorem reesAlg_graded (U : Z.affineOpens) : IsGradedSub (reesAlg K d U) := by
  intro x hx n
  rw [mem_reesAlg_iff, mem_W_iff] at hx ⊢
  intro e
  rw [AddMonoidAlgebra.coeff_single_apply]
  split_ifs with h
  · rw [h]; exact hx e
  · exact zero_mem _

/-- Restriction of the Rees algebras. -/
private noncomputable def lresA {U V : Z.affineOpens} (h : V.1 ≤ U.1) :
    ↥(reesAlg K d U) →+* ↥(reesAlg K d V) :=
  (lres h : Γ(Z, U.1)[T;T⁻¹] →+* Γ(Z, V.1)[T;T⁻¹]).restrict (reesAlg K d U).toSubring
    (reesAlg K d V).toSubring (fun x hx => by
      have hx' : x ∈ reesAlg K d U := hx
      exact (mem_reesAlg_iff K d V _).2 (lres_mem_W K d h ((mem_reesAlg_iff K d U _).1 hx')))

private theorem θA_natural {U V : Z.affineOpens} (h : V.1 ≤ U.1) (x : ↥(reesAlg K d U)) :
    θA p K d V (lresA K d h x) =
      (ySch p K d).presheaf.map (homOfLE ((yπ p K d).preimage_mono h)).op (θA p K d U x) := by
  show (θV p K d V.1).hom (reesEquiv p K d V (lresA K d h x)) = _
  have e1 : reesEquiv p K d V (lresA K d h x) =
      (reesLocal p K d).restrict (homOfLE h) (reesEquiv p K d U x) :=
    Subtype.ext (lamU_natural p h x.1)
  rw [e1]
  exact θV_natural p K d h _

end ActPrep

section ActMor

open Stacks.RelativeSpec

variable {k : Type u} [Field k] {Z : Scheme.{u}} (p : Z ⟶ Spec (.of k))
  (K : Z.IdealSheafData) (d : ℕ) {T : Scheme.{u}} (pr : T ⟶ ySch p K d) (u : Γ(T, ⊤)ˣ)

/-- The open `(pr ≫ π)⁻¹ U` of `T`. -/
private noncomputable abbrev qU (U : Z.Opens) : T.Opens := (pr ≫ yπ p K d) ⁻¹ᵁ U

/-- The unit `u` restricted to `(pr ≫ π)⁻¹ U`. -/
private noncomputable def uU (U : Z.Opens) : Γ(T, qU p K d pr U)ˣ :=
  Units.map (RingHom.toMonoidHom
    ((T.presheaf.map (homOfLE (le_top : qU p K d pr U ≤ ⊤)).op).hom)) u

/-- `pr^* : A(U) → Γ(T, (pr ≫ π)⁻¹ U)`. -/
private noncomputable def rhoU (U : Z.affineOpens) : ↥(reesAlg K d U) →+* Γ(T, qU p K d pr U.1) :=
  (pr.app (yπ p K d ⁻¹ᵁ U.1)).hom.comp (θA p K d U).toRingHom

/-- The coaction ring map `A(U) → Γ(T, (pr ≫ π)⁻¹ U)`: `x_e ↦ u^e pr^* x_e`. -/
private noncomputable def xiU (U : Z.affineOpens) : ↥(reesAlg K d U) →+* Γ(T, qU p K d pr U.1) :=
  gradedEval (reesAlg K d U) (reesAlg_graded K d U) (rhoU p K d pr U) (uU p K d pr u U.1)

/-- `Γ(Y, π⁻¹ U) → Γ(T, (pr ≫ π)⁻¹ U)`. -/
private noncomputable def psiAppU (U : Z.affineOpens) :
    Γ(ySch p K d, yπ p K d ⁻¹ᵁ U.1) →+* Γ(T, qU p K d pr U.1) :=
  (xiU p K d pr u U).comp (θA p K d U).symm.toRingHom

private theorem psiAppU_θA (U : Z.affineOpens) (x : ↥(reesAlg K d U)) :
    psiAppU p K d pr u U (θA p K d U x) = xiU p K d pr u U x := by
  show xiU p K d pr u U ((θA p K d U).symm (θA p K d U x)) = _
  rw [RingEquiv.symm_apply_apply]

private theorem xiU_single (U : Z.affineOpens) (n : ℤ) (r : Γ(Z, U.1))
    (h : (AddMonoidAlgebra.single n r : Γ(Z, U.1)[T;T⁻¹]) ∈ reesAlg K d U) :
    xiU p K d pr u U ⟨AddMonoidAlgebra.single n r, h⟩ =
      ((uU p K d pr u U.1 ^ (-n) : Γ(T, qU p K d pr U.1)ˣ) : Γ(T, qU p K d pr U.1)) *
        rhoU p K d pr U ⟨AddMonoidAlgebra.single n r, h⟩ :=
  gradedEval_single _ _ _ _ _ _ _

/-- Restriction of sections of `T` from `(pr ≫ π)⁻¹ V` to `(pr ≫ π)⁻¹ U`. -/
private noncomputable abbrev resT {U V : Z.Opens} (h : U ≤ V) :
    Γ(T, qU p K d pr V) →+* Γ(T, qU p K d pr U) :=
  (T.presheaf.map (homOfLE (((pr ≫ yπ p K d)).preimage_mono h)).op).hom

private theorem resT_uU {U V : Z.Opens} (h : U ≤ V) :
    Units.map (RingHom.toMonoidHom (resT p K d pr h)) (uU p K d pr u V) = uU p K d pr u U := by
  apply Units.ext
  show (resT p K d pr h) ((T.presheaf.map (homOfLE (le_top : qU p K d pr V ≤ ⊤)).op) u) =
    (T.presheaf.map (homOfLE (le_top : qU p K d pr U ≤ ⊤)).op) u
  rw [← CommRingCat.comp_apply, ← Functor.map_comp]
  rfl

private theorem resT_rhoU {U V : Z.affineOpens} (h : U.1 ≤ V.1) (x : ↥(reesAlg K d V)) :
    resT p K d pr h (rhoU p K d pr V x) = rhoU p K d pr U (lresA K d h x) := by
  show resT p K d pr h ((pr.app (yπ p K d ⁻¹ᵁ V.1)).hom (θA p K d V x)) =
    (pr.app (yπ p K d ⁻¹ᵁ U.1)).hom (θA p K d U (lresA K d h x))
  rw [θA_natural p K d h x]
  exact (app_map_apply' pr ((yπ p K d).preimage_mono h) (θA p K d V x)).symm

private theorem lresA_single {U V : Z.affineOpens} (h : V.1 ≤ U.1) (n : ℤ) (r : Γ(Z, U.1))
    (hm : (AddMonoidAlgebra.single n r : Γ(Z, U.1)[T;T⁻¹]) ∈ reesAlg K d U) :
    ∃ hm' : (AddMonoidAlgebra.single n ((Z.presheaf.map (homOfLE h).op).hom r) :
        Γ(Z, V.1)[T;T⁻¹]) ∈ reesAlg K d V,
      lresA K d h ⟨AddMonoidAlgebra.single n r, hm⟩ = ⟨AddMonoidAlgebra.single n _, hm'⟩ := by
  have e : lres h (AddMonoidAlgebra.single n r : Γ(Z, U.1)[T;T⁻¹]) =
      AddMonoidAlgebra.single n ((Z.presheaf.map (homOfLE h).op).hom r) :=
    AddMonoidAlgebra.mapRingHom_single _ _ _
  refine ⟨by rw [← e]; exact (lresA K d h ⟨_, hm⟩).2, Subtype.ext ?_⟩
  exact e

private theorem xi_res {U V : Z.affineOpens} (h : U.1 ≤ V.1) (x : ↥(reesAlg K d V)) :
    resT p K d pr h (xiU p K d pr u V x) = xiU p K d pr u U (lresA K d h x) := by
  have := ringHom_ext_mono (reesAlg K d V) (reesAlg_graded K d V)
    (f := (resT p K d pr h).comp (xiU p K d pr u V))
    (g := (xiU p K d pr u U).comp (lresA K d h)) (by
      intro n r hm
      obtain ⟨hm', e⟩ := lresA_single K d h n r hm
      show resT p K d pr h (xiU p K d pr u V ⟨AddMonoidAlgebra.single n r, hm⟩) =
        xiU p K d pr u U (lresA K d h ⟨AddMonoidAlgebra.single n r, hm⟩)
      rw [e, xiU_single, xiU_single, map_mul, resT_rhoU, e]
      congr 1
      have := resT_uU p K d pr u h
      rw [← this, ← map_zpow, Units.coe_map]
      rfl)
  exact RingHom.congr_fun this x

private theorem psiAppU_res {U V : Z.affineOpens} (h : U.1 ≤ V.1) (y : Γ(ySch p K d, yπ p K d ⁻¹ᵁ V.1)) :
    resT p K d pr h (psiAppU p K d pr u V y) =
      psiAppU p K d pr u U ((ySch p K d).presheaf.map
        (homOfLE ((yπ p K d).preimage_mono h)).op y) := by
  obtain ⟨x, rfl⟩ := (θA p K d V).surjective y
  rw [psiAppU_θA, ← θA_natural p K d h x, psiAppU_θA]
  exact xi_res p K d pr u h x

private theorem topIso_natural {X : Scheme.{u}} {U V : X.Opens} (e : U ≤ V) :
    (X.homOfLE e).appTop ≫ U.topIso.hom = V.topIso.hom ≫ X.presheaf.map (homOfLE e).op := by
  rw [Scheme.homOfLE_appTop, Scheme.Opens.topIso_hom, Scheme.Opens.topIso_hom]
  erw [← Functor.map_comp, ← Functor.map_comp]
  rfl

private theorem specHomEquiv_comp_left {B : CommRingCat.{u}} {T T' : Scheme.{u}} (g : T ⟶ T')
    (f : T' ⟶ Spec B) :
    specHomEquiv B T (g ≫ f) = specHomEquiv B T' f ≫ g.appTop := by
  rw [specHomEquiv_apply, specHomEquiv_apply, Scheme.Hom.comp_appTop, Category.assoc]

private theorem specHomEquiv_comp_right {B B' : CommRingCat.{u}} {T : Scheme.{u}} (φ : B ⟶ B')
    (f : T ⟶ Spec B') :
    specHomEquiv B T (f ≫ Spec.map φ) = φ ≫ specHomEquiv B' T f := by
  rw [specHomEquiv_apply, specHomEquiv_apply, Scheme.Hom.comp_appTop,
    ← Category.assoc, ← Category.assoc]
  congr 1
  exact (Scheme.ΓSpecIso_inv_naturality φ).symm

private theorem hom_ext_of_affinePreimages {S T W : Scheme.{u}} (f : T ⟶ S) {m₁ m₂ : T ⟶ W}
    (h : ∀ U : S.affineOpens, (f ⁻¹ᵁ U.1).ι ≫ m₁ = (f ⁻¹ᵁ U.1).ι ≫ m₂) : m₁ = m₂ := by
  have hc : ⨆ U : S.affineOpens, f ⁻¹ᵁ U.1 = ⊤ := by
    rw [← Scheme.Hom.preimage_iSup, iSup_affineOpens_eq_top]; rfl
  let 𝒰 := Scheme.openCoverOfIsOpenCover T (fun U : S.affineOpens => f ⁻¹ᵁ U.1) hc
  apply 𝒰.hom_ext
  intro U
  exact h U

private theorem ι_appLE_top {X : Scheme.{u}} (Q : X.Opens) {W : Scheme.{u}} (m : X ⟶ W) (V : W.Opens)
    (e : Q ≤ m ⁻¹ᵁ V) (e' : ⊤ ≤ (Q.ι ≫ m) ⁻¹ᵁ V) :
    (Q.ι ≫ m).appLE V ⊤ e' = m.appLE V Q e ≫ Q.topIso.inv := by
  rw [← Scheme.Hom.appLE_comp_appLE Q.ι m V Q ⊤ e (by simp)]
  congr 1
  rw [Scheme.Opens.ι_appLE, Scheme.Opens.topIso_inv]
  rfl

/-- The local action morphism `(pr ≫ π)⁻¹ U ⟶ π⁻¹ U ⊆ Y`. -/
private noncomputable def gLoc (U : Z.affineOpens) : (qU p K d pr U.1).toScheme ⟶ ySch p K d :=
  (specHomEquiv (Γ(ySch p K d, yπ p K d ⁻¹ᵁ U.1)) (qU p K d pr U.1).toScheme).symm
    (CommRingCat.ofHom (psiAppU p K d pr u U) ≫ (qU p K d pr U.1).topIso.inv) ≫
      (isAffineOpen_yπ p K d U).fromSpec

private theorem gLoc_compat {U V : Z.affineOpens} (h : U ≤ V) :
    T.homOfLE ((pr ≫ yπ p K d).preimage_mono h) ≫ gLoc p K d pr u V = gLoc p K d pr u U := by
  unfold gLoc
  rw [← IsAffineOpen.map_fromSpec (isAffineOpen_yπ p K d V) (isAffineOpen_yπ p K d U)
    (homOfLE ((yπ p K d).preimage_mono h)).op]
  rw [← Category.assoc, ← Category.assoc]
  congr 1
  apply (specHomEquiv _ _).injective
  rw [specHomEquiv_comp_left, specHomEquiv_comp_right, Equiv.apply_symm_apply,
    Equiv.apply_symm_apply]
  have hn := topIso_natural (X := T) ((pr ≫ yπ p K d).preimage_mono h)
  have hn' : (qU p K d pr V.1).topIso.inv ≫ (T.homOfLE ((pr ≫ yπ p K d).preimage_mono h)).appTop =
      T.presheaf.map (homOfLE ((pr ≫ yπ p K d).preimage_mono h)).op ≫
        (qU p K d pr U.1).topIso.inv := by
    rw [← cancel_mono (qU p K d pr U.1).topIso.hom, Category.assoc, hn, Category.assoc,
      Iso.inv_hom_id, Category.comp_id, ← Category.assoc, Iso.inv_hom_id, Category.id_comp]
  rw [← Category.assoc, Category.assoc (CommRingCat.ofHom _), hn', ← Category.assoc]
  congr 1
  ext y
  exact psiAppU_res p K d pr u h y

private theorem gLoc_appLE (U : Z.affineOpens) (e : ⊤ ≤ (gLoc p K d pr u U) ⁻¹ᵁ (yπ p K d ⁻¹ᵁ U.1)) :
    (gLoc p K d pr u U).appLE (yπ p K d ⁻¹ᵁ U.1) ⊤ e =
      CommRingCat.ofHom (psiAppU p K d pr u U) ≫ (qU p K d pr U.1).topIso.inv := by
  have hV := isAffineOpen_yπ p K d U
  set h := (specHomEquiv (Γ(ySch p K d, yπ p K d ⁻¹ᵁ U.1)) (qU p K d pr U.1).toScheme).symm
    (CommRingCat.ofHom (psiAppU p K d pr u U) ≫ (qU p K d pr U.1).topIso.inv) with hh
  have e1 : ⊤ ≤ hV.fromSpec ⁻¹ᵁ (yπ p K d ⁻¹ᵁ U.1) := hV.fromSpec_preimage_self.ge
  have e2 : (⊤ : (qU p K d pr U.1).toScheme.Opens) ≤ h ⁻¹ᵁ ⊤ := le_top
  have key := Scheme.Hom.appLE_comp_appLE h hV.fromSpec (yπ p K d ⁻¹ᵁ U.1) ⊤ ⊤ e1 e2
  have hg : gLoc p K d pr u U = h ≫ hV.fromSpec := rfl
  have e3 : ⊤ ≤ (h ≫ hV.fromSpec) ⁻¹ᵁ (yπ p K d ⁻¹ᵁ U.1) := hg ▸ e
  rw [appLE_congr_hom' hg _ _ e e3, ← key, fromSpec_appLE hV e1]
  have := (specHomEquiv_apply _ h)
  rw [hh, Equiv.apply_symm_apply] at this
  have e4 := appLE_top_top' h e2
  rw [e4]
  exact this.symm

/-- The action morphism `T ⟶ Y`, `x_e ↦ u^e pr^* x_e`. -/
private noncomputable def actMorU : T ⟶ ySch p K d :=
  Scheme.glueOverAffinePreimages (pr ≫ yπ p K d) (gLoc p K d pr u)
    (fun U V h => gLoc_compat p K d pr u h)

private theorem ι_actMorU (U : Z.affineOpens) :
    (qU p K d pr U.1).ι ≫ actMorU p K d pr u = gLoc p K d pr u U :=
  Scheme.ι_glueOverAffinePreimages _ _ _ U

private theorem actMorU_appLE (U : Z.affineOpens)
    (e : qU p K d pr U.1 ≤ actMorU p K d pr u ⁻¹ᵁ (yπ p K d ⁻¹ᵁ U.1)) :
    (actMorU p K d pr u).appLE (yπ p K d ⁻¹ᵁ U.1) (qU p K d pr U.1) e =
      CommRingCat.ofHom (psiAppU p K d pr u U) := by
  have e' : ⊤ ≤ ((qU p K d pr U.1).ι ≫ actMorU p K d pr u) ⁻¹ᵁ (yπ p K d ⁻¹ᵁ U.1) := by
    intro x _
    exact e x.2
  have h1 := ι_appLE_top (qU p K d pr U.1) (actMorU p K d pr u) (yπ p K d ⁻¹ᵁ U.1) e e'
  have e'' : ⊤ ≤ (gLoc p K d pr u U) ⁻¹ᵁ (yπ p K d ⁻¹ᵁ U.1) := by
    rw [← ι_actMorU p K d pr u U]; exact e'
  have h2 := gLoc_appLE p K d pr u U e''
  rw [appLE_congr_hom' (ι_actMorU p K d pr u U) _ _ e' e''] at h1
  rw [h2] at h1
  exact (cancel_mono _).1 h1.symm

private theorem hom_ext_Y {m₁ m₂ : T ⟶ ySch p K d} (hπ : m₁ ≫ yπ p K d = m₂ ≫ yπ p K d)
    (h : ∀ (U : Z.affineOpens) (e₁ : (m₁ ≫ yπ p K d) ⁻¹ᵁ U.1 ≤ m₁ ⁻¹ᵁ (yπ p K d ⁻¹ᵁ U.1))
      (e₂ : (m₁ ≫ yπ p K d) ⁻¹ᵁ U.1 ≤ m₂ ⁻¹ᵁ (yπ p K d ⁻¹ᵁ U.1)) (n : ℤ) (r : Γ(Z, U.1))
      (hm : (AddMonoidAlgebra.single n r : Γ(Z, U.1)[T;T⁻¹]) ∈ reesAlg K d U),
      m₁.appLE (yπ p K d ⁻¹ᵁ U.1) ((m₁ ≫ yπ p K d) ⁻¹ᵁ U.1) e₁
        (θA p K d U ⟨AddMonoidAlgebra.single n r, hm⟩) =
      m₂.appLE (yπ p K d ⁻¹ᵁ U.1) ((m₁ ≫ yπ p K d) ⁻¹ᵁ U.1) e₂
        (θA p K d U ⟨AddMonoidAlgebra.single n r, hm⟩)) : m₁ = m₂ := by
  apply hom_ext_of_affinePreimages (m₁ ≫ yπ p K d)
  intro U
  have e₁ : (m₁ ≫ yπ p K d) ⁻¹ᵁ U.1 ≤ m₁ ⁻¹ᵁ (yπ p K d ⁻¹ᵁ U.1) := le_rfl
  have e₂ : (m₁ ≫ yπ p K d) ⁻¹ᵁ U.1 ≤ m₂ ⁻¹ᵁ (yπ p K d ⁻¹ᵁ U.1) := by
    intro x hx
    have : (m₂ ≫ yπ p K d) x ∈ U.1 := by rw [← hπ]; exact hx
    exact this
  have e₁' : ⊤ ≤ (((m₁ ≫ yπ p K d) ⁻¹ᵁ U.1).ι ≫ m₁) ⁻¹ᵁ (yπ p K d ⁻¹ᵁ U.1) :=
    fun x _ => e₁ x.2
  have e₂' : ⊤ ≤ (((m₁ ≫ yπ p K d) ⁻¹ᵁ U.1).ι ≫ m₂) ⁻¹ᵁ (yπ p K d ⁻¹ᵁ U.1) := fun x _ => e₂ x.2
  apply Stacks.AffineAlgebraEquivalence.eq_of_appLE_eq (isAffineOpen_yπ p K d U) e₁' e₂'
  rw [ι_appLE_top _ m₁ _ e₁ e₁', ι_appLE_top _ m₂ _ e₂ e₂']
  congr 1
  have := ringHom_ext_mono (reesAlg K d U) (reesAlg_graded K d U)
    (f := (m₁.appLE (yπ p K d ⁻¹ᵁ U.1) ((m₁ ≫ yπ p K d) ⁻¹ᵁ U.1) e₁).hom.comp
      (θA p K d U).toRingHom)
    (g := (m₂.appLE (yπ p K d ⁻¹ᵁ U.1) ((m₁ ≫ yπ p K d) ⁻¹ᵁ U.1) e₂).hom.comp
      (θA p K d U).toRingHom) (fun n r hm => h U e₁ e₂ n r hm)
  ext y
  obtain ⟨x, rfl⟩ := (θA p K d U).surjective y
  exact RingHom.congr_fun this x

private theorem actMorU_le (U : Z.affineOpens) :
    qU p K d pr U.1 ≤ actMorU p K d pr u ⁻¹ᵁ (yπ p K d ⁻¹ᵁ U.1) := by
  intro x hx
  have h1 := ι_actMorU p K d pr u U
  have h2 : actMorU p K d pr u x = (gLoc p K d pr u U) ⟨x, hx⟩ := by
    rw [← h1]; rfl
  have hV := isAffineOpen_yπ p K d U
  show actMorU p K d pr u x ∈ (yπ p K d ⁻¹ᵁ U.1 : Set (ySch p K d))
  rw [h2, ← hV.range_fromSpec]
  exact ⟨_, rfl⟩

private theorem actMorU_mono (U : Z.affineOpens) (n : ℤ) (r : Γ(Z, U.1))
    (hm : (AddMonoidAlgebra.single n r : Γ(Z, U.1)[T;T⁻¹]) ∈ reesAlg K d U)
    (e : qU p K d pr U.1 ≤ actMorU p K d pr u ⁻¹ᵁ (yπ p K d ⁻¹ᵁ U.1)) :
    (actMorU p K d pr u).appLE (yπ p K d ⁻¹ᵁ U.1) (qU p K d pr U.1) e
      (θA p K d U ⟨AddMonoidAlgebra.single n r, hm⟩) =
      ((uU p K d pr u U.1 ^ (-n) : Γ(T, qU p K d pr U.1)ˣ) : Γ(T, qU p K d pr U.1)) *
        @id Γ(T, qU p K d pr U.1)
          ((pr.app (yπ p K d ⁻¹ᵁ U.1)) (θA p K d U ⟨AddMonoidAlgebra.single n r, hm⟩)) := by
  rw [actMorU_appLE]
  exact (psiAppU_θA p K d pr u U _).trans (xiU_single p K d pr u U n r hm)

private theorem actMorU_comp_π : actMorU p K d pr u ≫ yπ p K d = pr ≫ yπ p K d := by
  apply hom_ext_of_affinePreimages (pr ≫ yπ p K d)
  intro U
  have hU : IsAffineOpen U.1 := U.2
  have e0 := actMorU_le p K d pr u U
  have e1 : ⊤ ≤ ((qU p K d pr U.1).ι ≫ actMorU p K d pr u ≫ yπ p K d) ⁻¹ᵁ U.1 := by
    intro x _
    have := e0 x.2
    exact this
  have e2 : ⊤ ≤ ((qU p K d pr U.1).ι ≫ pr ≫ yπ p K d) ⁻¹ᵁ U.1 := by
    intro x _
    exact x.2
  rw [← Category.assoc, ← Category.assoc]
  apply Stacks.AffineAlgebraEquivalence.eq_of_appLE_eq hU e1 e2
  have e0' : qU p K d pr U.1 ≤ (actMorU p K d pr u ≫ yπ p K d) ⁻¹ᵁ U.1 := e0
  have e3 : qU p K d pr U.1 ≤ (pr ≫ yπ p K d) ⁻¹ᵁ U.1 := le_rfl
  rw [ι_appLE_top (qU p K d pr U.1) (actMorU p K d pr u ≫ yπ p K d) U.1 e0' e1,
    ι_appLE_top (qU p K d pr U.1) (pr ≫ yπ p K d) U.1 e3 e2]
  congr 1
  rw [← Scheme.Hom.appLE_comp_appLE (actMorU p K d pr u) (yπ p K d) U.1 (yπ p K d ⁻¹ᵁ U.1)
    (qU p K d pr U.1) le_rfl e0, ← Scheme.Hom.appLE_comp_appLE pr (yπ p K d) U.1
    (yπ p K d ⁻¹ᵁ U.1) (qU p K d pr U.1) le_rfl le_rfl, actMorU_appLE]
  ext r
  have hr : (yπ p K d).appLE U.1 (yπ p K d ⁻¹ᵁ U.1) le_rfl r =
      θA p K d U (algebraMap Γ(Z, U.1) (reesAlg K d U) r) := by
    rw [Scheme.Hom.appLE_eq_app]; exact (θA_algebraMap p K d U r).symm
  show psiAppU p K d pr u U ((yπ p K d).appLE U.1 (yπ p K d ⁻¹ᵁ U.1) le_rfl r) =
    (pr.appLE (yπ p K d ⁻¹ᵁ U.1) (qU p K d pr U.1) le_rfl)
      ((yπ p K d).appLE U.1 (yπ p K d ⁻¹ᵁ U.1) le_rfl r)
  rw [hr, psiAppU_θA]
  have hC : (C r : Γ(Z, U.1)[T;T⁻¹]) = AddMonoidAlgebra.single 0 r := by
    rw [single_eq_C_mul_T]; simp
  have hmem : (AddMonoidAlgebra.single 0 r : Γ(Z, U.1)[T;T⁻¹]) ∈ reesAlg K d U := by
    rw [← hC]; exact Subalgebra.algebraMap_mem _ _
  have h0 : algebraMap Γ(Z, U.1) (reesAlg K d U) r = ⟨AddMonoidAlgebra.single 0 r, hmem⟩ :=
    Subtype.ext hC
  rw [h0, xiU_single]
  simp only [neg_zero, zpow_zero, Units.val_one, one_mul]
  have := Scheme.Hom.app_eq_appLE pr (U := yπ p K d ⁻¹ᵁ U.1)
  exact congr($(this) _)

private theorem appLE_top_res' {P Q : Scheme.{u}} (f : P ⟶ Q) (W : Q.Opens) (O : P.Opens)
    (hO : O ≤ f ⁻¹ᵁ W) (s : Γ(Q, ⊤)) :
    Scheme.Hom.appLE f W O hO (Q.presheaf.map (homOfLE le_top).op s) =
      P.presheaf.map (homOfLE le_top).op (f.appTop s) := by
  simp only [Scheme.Hom.appLE, CommRingCat.comp_apply]
  rw [app_map_apply' f le_top s, ← CommRingCat.comp_apply, ← Functor.map_comp]
  rfl

private theorem hom_ext_Y' {f : T ⟶ Z} {m₁ m₂ : T ⟶ ySch p K d} (h₁ : m₁ ≫ yπ p K d = f)
    (h₂ : m₂ ≫ yπ p K d = f)
    (h : ∀ (U : Z.affineOpens) (e₁ : f ⁻¹ᵁ U.1 ≤ m₁ ⁻¹ᵁ (yπ p K d ⁻¹ᵁ U.1))
      (e₂ : f ⁻¹ᵁ U.1 ≤ m₂ ⁻¹ᵁ (yπ p K d ⁻¹ᵁ U.1)) (n : ℤ) (r : Γ(Z, U.1))
      (hm : (AddMonoidAlgebra.single n r : Γ(Z, U.1)[T;T⁻¹]) ∈ reesAlg K d U),
      m₁.appLE (yπ p K d ⁻¹ᵁ U.1) (f ⁻¹ᵁ U.1) e₁ (θA p K d U ⟨AddMonoidAlgebra.single n r, hm⟩) =
      m₂.appLE (yπ p K d ⁻¹ᵁ U.1) (f ⁻¹ᵁ U.1) e₂ (θA p K d U ⟨AddMonoidAlgebra.single n r, hm⟩)) :
    m₁ = m₂ := by
  subst h₁
  exact hom_ext_Y p K d h₂.symm h

/-- Characterization of the action morphism by its values on monomials. -/
private theorem actMorU_eq_of {m : T ⟶ ySch p K d} (hπ : m ≫ yπ p K d = pr ≫ yπ p K d)
    (h : ∀ (U : Z.affineOpens) (n : ℤ) (r : Γ(Z, U.1))
      (hm : (AddMonoidAlgebra.single n r : Γ(Z, U.1)[T;T⁻¹]) ∈ reesAlg K d U)
      (e : qU p K d pr U.1 ≤ m ⁻¹ᵁ (yπ p K d ⁻¹ᵁ U.1)),
      m.appLE (yπ p K d ⁻¹ᵁ U.1) (qU p K d pr U.1) e
        (θA p K d U ⟨AddMonoidAlgebra.single n r, hm⟩) =
      ((uU p K d pr u U.1 ^ (-n) : Γ(T, qU p K d pr U.1)ˣ) : Γ(T, qU p K d pr U.1)) *
        @id Γ(T, qU p K d pr U.1)
          ((pr.app (yπ p K d ⁻¹ᵁ U.1)) (θA p K d U ⟨AddMonoidAlgebra.single n r, hm⟩))) :
    m = actMorU p K d pr u := by
  apply hom_ext_Y' p K d hπ (actMorU_comp_π p K d pr u)
  intro U e₁ e₂ n r hm
  rw [h U n r hm e₁]
  exact (actMorU_mono p K d pr u U n r hm e₂).symm

end ActMor

section ActMor2

open Stacks.RelativeSpec

variable {k : Type u} [Field k] {Z : Scheme.{u}} (p : Z ⟶ Spec (.of k))
  (K : Z.IdealSheafData) (d : ℕ) {T : Scheme.{u}} (pr : T ⟶ ySch p K d) (u : Γ(T, ⊤)ˣ)

/-- The unit `u` restricted to an open `Q`. -/
private noncomputable abbrev uQ (Q : T.Opens) (u : Γ(T, ⊤)ˣ) : Γ(T, Q)ˣ :=
  Units.map (RingHom.toMonoidHom ((T.presheaf.map (homOfLE (le_top : Q ≤ ⊤)).op).hom)) u

private theorem uQ_res {Q Q' : T.Opens} (h : Q' ≤ Q) (u : Γ(T, ⊤)ˣ) :
    Units.map (RingHom.toMonoidHom (T.presheaf.map (homOfLE h).op).hom) (uQ Q u) = uQ Q' u := by
  apply Units.ext
  show (T.presheaf.map (homOfLE h).op) ((T.presheaf.map (homOfLE (le_top : Q ≤ ⊤)).op) u) =
    (T.presheaf.map (homOfLE (le_top : Q' ≤ ⊤)).op) u
  rw [← CommRingCat.comp_apply, ← Functor.map_comp]
  rfl

private theorem actMorU_mono_Q (U : Z.affineOpens) (n : ℤ) (r : Γ(Z, U.1))
    (hm : (AddMonoidAlgebra.single n r : Γ(Z, U.1)[T;T⁻¹]) ∈ reesAlg K d U)
    {Q : T.Opens} (hQ : Q ≤ qU p K d pr U.1)
    (e : Q ≤ actMorU p K d pr u ⁻¹ᵁ (yπ p K d ⁻¹ᵁ U.1)) (e' : Q ≤ pr ⁻¹ᵁ (yπ p K d ⁻¹ᵁ U.1)) :
    (actMorU p K d pr u).appLE (yπ p K d ⁻¹ᵁ U.1) Q e
      (θA p K d U ⟨AddMonoidAlgebra.single n r, hm⟩) =
      ((uQ Q u ^ (-n) : Γ(T, Q)ˣ) : Γ(T, Q)) *
        @id Γ(T, Q) (pr.appLE (yπ p K d ⁻¹ᵁ U.1) Q e'
          (θA p K d U ⟨AddMonoidAlgebra.single n r, hm⟩)) := by
  have h1 := congr($(Scheme.Hom.appLE_map (actMorU p K d pr u) (actMorU_le p K d pr u U)
    (homOfLE hQ).op) (θA p K d U ⟨AddMonoidAlgebra.single n r, hm⟩))
  have h2 := congr($(Scheme.Hom.appLE_map pr
    (le_rfl : qU p K d pr U.1 ≤ pr ⁻¹ᵁ (yπ p K d ⁻¹ᵁ U.1))
    (homOfLE hQ).op) (θA p K d U ⟨AddMonoidAlgebra.single n r, hm⟩))
  rw [CommRingCat.comp_apply] at h1 h2
  refine Eq.trans h1.symm ?_
  have hm' := actMorU_mono p K d pr u U n r hm (actMorU_le p K d pr u U)
  have := congrArg (T.presheaf.map (homOfLE hQ).op).hom hm'
  rw [map_mul] at this
  refine this.trans ?_
  congr 1
  · have := uQ_res hQ u
    rw [← this, ← map_zpow]
    rfl

private theorem actMorU_mul (u₁ u₂ : Γ(T, ⊤)ˣ) :
    actMorU p K d (actMorU p K d pr u₂) u₁ = actMorU p K d pr (u₁ * u₂) := by
  refine actMorU_eq_of p K d pr (u₁ * u₂) ((actMorU_comp_π p K d _ u₁).trans
    (actMorU_comp_π p K d pr u₂)) ?_
  intro U n r hm e
  have e1 : qU p K d pr U.1 ≤ qU p K d (actMorU p K d pr u₂) U.1 := by
    intro x hx
    show (actMorU p K d pr u₂ ≫ yπ p K d) x ∈ U.1
    rw [actMorU_comp_π]; exact hx
  have e2 : qU p K d pr U.1 ≤ actMorU p K d pr u₂ ⁻¹ᵁ (yπ p K d ⁻¹ᵁ U.1) := fun x hx => e1 hx
  rw [actMorU_mono_Q p K d (actMorU p K d pr u₂) u₁ U n r hm e1 e e2,
    actMorU_mono_Q p K d pr u₂ U n r hm le_rfl e2 le_rfl]
  have key : uQ (qU p K d pr U.1) (u₁ * u₂) =
      uQ (qU p K d pr U.1) u₁ * uQ (qU p K d pr U.1) u₂ := map_mul _ _ _
  have hB := congr($(Scheme.Hom.app_eq_appLE pr (U := yπ p K d ⁻¹ᵁ U.1))
    (θA p K d U ⟨AddMonoidAlgebra.single n r, hm⟩))
  show _ = ((uQ (qU p K d pr U.1) (u₁ * u₂) ^ (-n) : Γ(T, qU p K d pr U.1)ˣ) :
    Γ(T, qU p K d pr U.1)) * _
  rw [key, mul_zpow, Units.val_mul, mul_assoc]
  simp only [id]
  rw [hB]
  rfl

private theorem actMorU_one : actMorU p K d pr 1 = pr := by
  symm
  refine actMorU_eq_of p K d pr 1 rfl ?_
  intro U n r hm e
  have h1 : uU p K d pr 1 U.1 = 1 := map_one _
  rw [h1, one_zpow, Units.val_one, one_mul]
  have := congr($(Scheme.Hom.app_eq_appLE pr (U := yπ p K d ⁻¹ᵁ U.1))
    (θA p K d U ⟨AddMonoidAlgebra.single n r, hm⟩))
  exact this.symm

private theorem actMorU_comp {T₂ : Scheme.{u}} (h : T₂ ⟶ T) :
    h ≫ actMorU p K d pr u =
      actMorU p K d (h ≫ pr) (Units.map (RingHom.toMonoidHom h.appTop.hom) u) := by
  refine actMorU_eq_of p K d (h ≫ pr) _ ?_ ?_
  · rw [Category.assoc, actMorU_comp_π, Category.assoc]
  · intro U n r hm e
    have e' : qU p K d pr U.1 ≤ actMorU p K d pr u ⁻¹ᵁ (yπ p K d ⁻¹ᵁ U.1) :=
      actMorU_le p K d pr u U
    have e'' : qU p K d (h ≫ pr) U.1 ≤ h ⁻¹ᵁ (qU p K d pr U.1) := le_rfl
    have c1 := congr($(Scheme.Hom.appLE_comp_appLE h (actMorU p K d pr u) (yπ p K d ⁻¹ᵁ U.1)
      (qU p K d pr U.1) (qU p K d (h ≫ pr) U.1) e' e'')
        (θA p K d U ⟨AddMonoidAlgebra.single n r, hm⟩))
    rw [CommRingCat.comp_apply] at c1
    have c2 := congr($(Scheme.Hom.appLE_comp_appLE h pr (yπ p K d ⁻¹ᵁ U.1)
      (qU p K d pr U.1) (qU p K d (h ≫ pr) U.1) le_rfl e'')
        (θA p K d U ⟨AddMonoidAlgebra.single n r, hm⟩))
    rw [CommRingCat.comp_apply] at c2
    have hu : Units.map (RingHom.toMonoidHom
        (Scheme.Hom.appLE h (qU p K d pr U.1) (qU p K d (h ≫ pr) U.1) e'').hom)
          (uU p K d pr u U.1) =
        uU p K d (h ≫ pr) (Units.map (RingHom.toMonoidHom h.appTop.hom) u) U.1 := by
      exact Units.ext
        (appLE_top_res' h (qU p K d pr U.1) (qU p K d (h ≫ pr) U.1) e'' (u : Γ(T, ⊤)))
    have hA := congr($(Scheme.Hom.app_eq_appLE (h ≫ pr) (U := yπ p K d ⁻¹ᵁ U.1))
      (θA p K d U ⟨AddMonoidAlgebra.single n r, hm⟩))
    have hB := congr($(Scheme.Hom.app_eq_appLE pr (U := yπ p K d ⁻¹ᵁ U.1))
      (θA p K d U ⟨AddMonoidAlgebra.single n r, hm⟩))
    rw [← c1, actMorU_mono p K d pr u U n r hm e', map_mul]
    congr 1
    · rw [← hu, ← map_zpow, Units.coe_map]; rfl
    · simp only [id]
      rw [hA, hB]
      exact c2

end ActMor2

section Final

open MonObj

variable {k : Type u} [Field k] {Z : Scheme.{u}} (p : Z ⟶ Spec (.of k))
  (K : Z.IdealSheafData) (d : ℕ)

/-- The multiplicative group over `Spec k`. -/
private noncomputable abbrev gmOver (k : Type u) [Field k] : Over (Spec (.of k)) :=
  (Spec (.of k[T;T⁻¹])).asOver (Spec (.of k))

/-- The scheme `Spec_Z A` over `Spec k`. -/
private noncomputable abbrev reesOver : Over (Spec (.of k)) := Over.mk (yπ p K d ≫ p)

/-- The coordinate `T` of `𝔾ₘ` pulled back along a point. -/
private noncomputable abbrev coordOf {S : Over (Spec (.of k))} (t : S ⟶ gmOver k) : Γ(S.left, ⊤) :=
  t.left.appTop ((Scheme.ΓSpecIso (.of k[T;T⁻¹])).inv (T 1))

private theorem isUnit_coordOf {S : Over (Spec (.of k))} (t : S ⟶ gmOver k) : IsUnit (coordOf t) :=
  ((LaurentPolynomial.isUnit_T 1 : IsUnit (T 1 : k[T;T⁻¹])).map
    (Scheme.ΓSpecIso (.of k[T;T⁻¹])).inv.hom).map t.left.appTop.hom

/-- The unit `T` pulled back along a point. -/
private noncomputable def cUnit {S : Over (Spec (.of k))} (t : S ⟶ gmOver k) : Γ(S.left, ⊤)ˣ :=
  (isUnit_coordOf t).unit

/-- The action morphism of `𝔾ₘ` on `Spec_Z A`. -/
private noncomputable def smulMor : (gmOver k ⊗ reesOver p K d).left ⟶ ySch p K d :=
  actMorU p K d (snd (gmOver k) (reesOver p K d)).left (cUnit (fst (gmOver k) (reesOver p K d)))

private theorem smulMor_w : smulMor p K d ≫ (reesOver p K d).hom = (gmOver k ⊗ reesOver p K d).hom := by
  unfold smulMor
  show _ ≫ yπ p K d ≫ p = _
  rw [← Category.assoc, actMorU_comp_π, Category.assoc]
  exact Over.w (snd (gmOver k) (reesOver p K d))

/-- The action as a morphism in `Over (Spec k)`. -/
private noncomputable def smulHom : gmOver k ⊗ reesOver p K d ⟶ reesOver p K d :=
  Over.homMk (smulMor p K d) (smulMor_w p K d)

private theorem smulHom_pt {S : Over (Spec (.of k))} (u : S ⟶ gmOver k) (y : S ⟶ reesOver p K d) :
    (lift u y ≫ smulHom p K d).left = actMorU p K d y.left (cUnit u) := by
  show (lift u y).left ≫ smulMor p K d = _
  unfold smulMor
  rw [actMorU_comp]
  have e1 : (lift u y).left ≫ (snd (gmOver k) (reesOver p K d)).left = y.left :=
    congrArg Over.Hom.left (lift_snd u y)
  have e2 : Units.map (RingHom.toMonoidHom (lift u y).left.appTop.hom)
      (cUnit (fst (gmOver k) (reesOver p K d))) = cUnit u := by
    apply Units.ext
    show (lift u y).left.appTop ((fst (gmOver k) (reesOver p K d)).left.appTop
      ((Scheme.ΓSpecIso (.of k[T;T⁻¹])).inv (T 1))) = u.left.appTop _
    have := congrArg (fun t : S ⟶ gmOver k => t.left.appTop
      ((Scheme.ΓSpecIso (.of k[T;T⁻¹])).inv (T 1))) (lift_fst u y)
    simp only [Over.comp_left, Scheme.Hom.comp_appTop] at this
    exact this
  rw [e1, e2]

attribute [local instance] Hom.monoid

private theorem appTop_comp_specMap_inv' {A B : Type u} [CommRing A] [CommRing B] (Φ : B →+* A)
    {Y : Scheme.{u}} (j : Y ⟶ Spec (.of A)) (r : B) :
    (j ≫ Spec.map (CommRingCat.ofHom Φ)).appTop ((Scheme.ΓSpecIso (.of B)).inv r) =
      j.appTop ((Scheme.ΓSpecIso (.of A)).inv (Φ r)) := by
  rw [Scheme.Hom.comp_appTop, ConcreteCategory.comp_apply, appTop_specMap_inv']

/-- The coordinate of a product in `𝔾ₘ` is the product of the coordinates. -/
private theorem coordOf_mul {S : Over (Spec (.of k))} (a b : S ⟶ gmOver k) :
    coordOf (a * b) = coordOf a * coordOf b := by
  have hmul : (a * b).left = ((lift a b).left ≫ (pullbackSpecIso k k[T;T⁻¹] k[T;T⁻¹]).hom) ≫
      Spec.map (CommRingCat.ofHom (Bialgebra.comulAlgHom k k[T;T⁻¹]).toRingHom) := by
    rw [Hom.mul_def, Over.comp_left]
    show _ = _
    rw [mul_spec_asOver_spec_left]
    exact (Category.assoc _ _ _).symm
  have lfst : (lift a b).left ≫ Limits.pullback.fst
      (Spec.map (CommRingCat.ofHom (algebraMap k k[T;T⁻¹])))
      (Spec.map (CommRingCat.ofHom (algebraMap k k[T;T⁻¹]))) = a.left := by
    rw [Over.lift_left]
    exact Limits.pullback.lift_fst _ _ _
  have lsnd : (lift a b).left ≫ Limits.pullback.snd
      (Spec.map (CommRingCat.ofHom (algebraMap k k[T;T⁻¹])))
      (Spec.map (CommRingCat.ofHom (algebraMap k k[T;T⁻¹]))) = b.left := by
    rw [Over.lift_left]
    exact Limits.pullback.lift_snd _ _ _
  have hL : ((lift a b).left ≫ (pullbackSpecIso k k[T;T⁻¹] k[T;T⁻¹]).hom) ≫
      Spec.map (CommRingCat.ofHom
        (Algebra.TensorProduct.includeLeftRingHom (R := k) (A := k[T;T⁻¹])
          (B := k[T;T⁻¹]))) = a.left :=
    (Category.assoc _ _ _).trans <|
      (congrArg (fun t => (lift a b).left ≫ t) (pullbackSpecIso_hom_fst k k[T;T⁻¹]
        k[T;T⁻¹])).trans lfst
  have hR : ((lift a b).left ≫ (pullbackSpecIso k k[T;T⁻¹] k[T;T⁻¹]).hom) ≫
      Spec.map (CommRingCat.ofHom
        (Algebra.TensorProduct.includeRight (R := k) (A := k[T;T⁻¹])
          (B := k[T;T⁻¹])).toRingHom) = b.left :=
    (Category.assoc _ _ _).trans <|
      (congrArg (fun t => (lift a b).left ≫ t) (pullbackSpecIso_hom_snd k k[T;T⁻¹]
        k[T;T⁻¹])).trans lsnd
  generalize ((lift a b).left ≫ (pullbackSpecIso k k[T;T⁻¹] k[T;T⁻¹]).hom) = Q at hL hR hmul
  have e0 : coordOf (a * b) = (Q ≫ Spec.map (CommRingCat.ofHom
      (Bialgebra.comulAlgHom k k[T;T⁻¹]).toRingHom)).appTop
        ((Scheme.ΓSpecIso (.of k[T;T⁻¹])).inv (T 1)) :=
    congrArg (fun F => F.appTop ((Scheme.ΓSpecIso (.of k[T;T⁻¹])).inv (T 1))) hmul
  have e1 := appTop_comp_specMap_inv' (Bialgebra.comulAlgHom k k[T;T⁻¹]).toRingHom Q (T 1)
  have eL := congrArg (fun F => F.appTop ((Scheme.ΓSpecIso (.of k[T;T⁻¹])).inv (T 1))) hL
  have eR := congrArg (fun F => F.appTop ((Scheme.ΓSpecIso (.of k[T;T⁻¹])).inv (T 1))) hR
  have e2 := appTop_comp_specMap_inv'
    (Algebra.TensorProduct.includeLeftRingHom (R := k) (A := k[T;T⁻¹]) (B := k[T;T⁻¹])) Q (T 1)
  have e3 := appTop_comp_specMap_inv'
    (Algebra.TensorProduct.includeRight (R := k) (A := k[T;T⁻¹]) (B := k[T;T⁻¹])).toRingHom
    Q (T 1)
  have hc : (Bialgebra.comulAlgHom k k[T;T⁻¹]).toRingHom (T 1) =
      Algebra.TensorProduct.includeLeftRingHom (T 1) *
        (Algebra.TensorProduct.includeRight (R := k) (A := k[T;T⁻¹])
          (B := k[T;T⁻¹])).toRingHom (T 1) := by
    have h1 : (T 1 : k[T;T⁻¹]) = AddMonoidAlgebra.of' k ℤ 1 := by
      rw [AddMonoidAlgebra.of'_apply]; rfl
    rw [h1]
    simp [AddMonoidAlgebra.of'_apply, Algebra.TensorProduct.tmul_mul_tmul]
  have fL : Q.appTop ((Scheme.ΓSpecIso (.of (TensorProduct k k[T;T⁻¹] k[T;T⁻¹]))).inv
      (Algebra.TensorProduct.includeLeftRingHom (T 1))) = coordOf a :=
    e2.symm.trans eL
  have fR : Q.appTop ((Scheme.ΓSpecIso (.of (TensorProduct k k[T;T⁻¹] k[T;T⁻¹]))).inv
      ((Algebra.TensorProduct.includeRight (R := k) (A := k[T;T⁻¹])
        (B := k[T;T⁻¹])).toRingHom (T 1))) = coordOf b :=
    e3.symm.trans eR
  refine e0.trans (e1.trans ?_)
  rw [hc, map_mul, map_mul, fL, fR]

private theorem cUnit_mul {S : Over (Spec (.of k))} (a b : S ⟶ gmOver k) :
    cUnit (a * b) = cUnit a * cUnit b :=
  Units.ext (coordOf_mul a b)

private theorem counit_T_one : (Bialgebra.counitAlgHom k k[T;T⁻¹]) (T 1) = 1 := by
  have h1 : (T 1 : k[T;T⁻¹]) = AddMonoidAlgebra.of' k ℤ 1 := by
    rw [AddMonoidAlgebra.of'_apply]; rfl
  rw [h1]
  simp [AddMonoidAlgebra.of'_apply]

private theorem coordOf_one {S : Over (Spec (.of k))} :
    coordOf (toUnit S ≫ η[gmOver k]) = 1 := by
  have h : (η[gmOver k] : 𝟙_ (Over (Spec (.of k))) ⟶ gmOver k).left =
      Spec.map (CommRingCat.ofHom (Bialgebra.counitAlgHom k k[T;T⁻¹]).toRingHom) :=
    one_spec_asOver_spec_left
  have key := appTop_comp_specMap_inv' (A := k) (B := k[T;T⁻¹])
    (Bialgebra.counitAlgHom k k[T;T⁻¹]).toRingHom ((toUnit S).left : S.left ⟶ Spec (.of k)) (T 1)
  have this : (Bialgebra.counitAlgHom k k[T;T⁻¹]).toRingHom (T 1) = 1 := counit_T_one
  rw [this, map_one] at key
  have h2 : ((toUnit S ≫ η[gmOver k]).left) =
      ((toUnit S).left : S.left ⟶ Spec (.of k)) ≫
        Spec.map (CommRingCat.ofHom (Bialgebra.counitAlgHom k k[T;T⁻¹]).toRingHom) := by
    rw [Over.comp_left, h]
    rfl
  have h3 : coordOf (toUnit S ≫ η[gmOver k]) =
      (((toUnit S).left : S.left ⟶ Spec (.of k)) ≫
        Spec.map (CommRingCat.ofHom (Bialgebra.counitAlgHom k k[T;T⁻¹]).toRingHom)).appTop
          ((Scheme.ΓSpecIso (.of k[T;T⁻¹])).inv (T 1)) :=
    congrArg (fun F : S.left ⟶ (gmOver k).left => F.appTop
      ((Scheme.ΓSpecIso (.of k[T;T⁻¹])).inv (T 1))) h2
  exact h3.trans (key.trans (map_one _))

private theorem cUnit_one {S : Over (Spec (.of k))} : cUnit (toUnit S ≫ η[gmOver k]) = 1 :=
  Units.ext coordOf_one

private theorem pt_one {S : Over (Spec (.of k))} (y : S ⟶ reesOver p K d) :
    lift (toUnit S ≫ η[gmOver k]) y ≫ smulHom p K d = y := by
  apply Over.OverMorphism.ext
  rw [smulHom_pt, cUnit_one, actMorU_one]

private theorem pt_mul {S : Over (Spec (.of k))} (u₁ u₂ : S ⟶ gmOver k) (y : S ⟶ reesOver p K d) :
    lift (u₁ * u₂) y ≫ smulHom p K d =
      lift u₁ (lift u₂ y ≫ smulHom p K d) ≫ smulHom p K d := by
  apply Over.OverMorphism.ext
  rw [smulHom_pt p K d (u₁ * u₂) y, smulHom_pt p K d u₁ (lift u₂ y ≫ smulHom p K d),
    smulHom_pt p K d u₂ y, cUnit_mul, actMorU_mul]

/-- The `𝔾ₘ`-action on `Spec_Z A`. -/
@[instance_reducible]
private noncomputable def reesModObj : ModObj (gmOver k) (reesOver p K d) where
  smul := smulHom p K d
  one_smul := by
    show η[gmOver k] ▷ reesOver p K d ≫ smulHom p K d = (λ_ (reesOver p K d)).hom
    have e1 : η[gmOver k] ▷ reesOver p K d =
        lift (toUnit (𝟙_ (Over (Spec (.of k))) ⊗ reesOver p K d) ≫ η[gmOver k])
          (snd (𝟙_ (Over (Spec (.of k)))) (reesOver p K d)) := by
      apply CartesianMonoidalCategory.hom_ext
      · rw [whiskerRight_fst, lift_fst]
        congr 1
      · rw [whiskerRight_snd, lift_snd]
    rw [e1, pt_one, leftUnitor_hom]
  mul_smul := by
    show μ[gmOver k] ▷ reesOver p K d ≫ smulHom p K d =
      (α_ (gmOver k) (gmOver k) (reesOver p K d)).hom ≫ gmOver k ◁ smulHom p K d ≫ smulHom p K d
    have key := pt_mul p K d (S := (gmOver k ⊗ gmOver k) ⊗ reesOver p K d)
      (fst (gmOver k ⊗ gmOver k) (reesOver p K d) ≫ fst (gmOver k) (gmOver k))
      (fst (gmOver k ⊗ gmOver k) (reesOver p K d) ≫ snd (gmOver k) (gmOver k)) (snd (gmOver k ⊗ gmOver k) (reesOver p K d))
    have eL : μ[gmOver k] ▷ reesOver p K d =
        lift ((fst (gmOver k ⊗ gmOver k) (reesOver p K d) ≫ fst (gmOver k) (gmOver k)) *
          (fst (gmOver k ⊗ gmOver k) (reesOver p K d) ≫ snd (gmOver k) (gmOver k)))
          (snd (gmOver k ⊗ gmOver k) (reesOver p K d)) := by
      apply CartesianMonoidalCategory.hom_ext
      · simp [Hom.mul_def]
      · simp
    have eR : (α_ (gmOver k) (gmOver k) (reesOver p K d)).hom ≫ gmOver k ◁ smulHom p K d =
        lift (fst (gmOver k ⊗ gmOver k) (reesOver p K d) ≫ fst (gmOver k) (gmOver k))
          (lift (fst (gmOver k ⊗ gmOver k) (reesOver p K d) ≫ snd (gmOver k) (gmOver k))
            (snd (gmOver k ⊗ gmOver k) (reesOver p K d)) ≫ smulHom p K d) := by
      apply CartesianMonoidalCategory.hom_ext
      · simp
      · have eα : (α_ (gmOver k) (gmOver k) (reesOver p K d)).hom ≫ snd (gmOver k) (gmOver k ⊗ reesOver p K d) =
            lift (fst (gmOver k ⊗ gmOver k) (reesOver p K d) ≫ snd (gmOver k) (gmOver k))
              (snd (gmOver k ⊗ gmOver k) (reesOver p K d)) := by
          apply CartesianMonoidalCategory.hom_ext <;> simp
        rw [Category.assoc, whiskerLeft_snd, ← Category.assoc, eα, lift_snd]
    rw [← Category.assoc, eL, eR]
    exact key

/-- `ψ(T e)` is the `e`-th power of the unit `ψ(T)`. -/
private theorem T_zpow_unit {R S : Type*} [CommRing R] [CommRing S] (ψ : R[T;T⁻¹] →+* S) (e : ℤ) :
    ((((LaurentPolynomial.isUnit_T 1 : IsUnit (T 1 : R[T;T⁻¹])).map ψ).unit ^ e : Sˣ) : S) =
      ψ (T e) := by
  set u : Sˣ := ((LaurentPolynomial.isUnit_T 1 : IsUnit (T 1 : R[T;T⁻¹])).map ψ).unit with hu
  have hval : (u : S) = ψ (T 1) := rfl
  have h1 : ψ (T 1) * ψ (T (-1)) = 1 := by rw [← map_mul, ← T_add]; simp
  have hinv : ((u⁻¹ : Sˣ) : S) = ψ (T (-1)) := by
    calc ((u⁻¹ : Sˣ) : S) = (u⁻¹ : Sˣ) * (ψ (T 1) * ψ (T (-1))) := by rw [h1, _root_.mul_one]
      _ = ((u⁻¹ : Sˣ) * (u : S)) * ψ (T (-1)) := by rw [hval, _root_.mul_assoc]
      _ = ψ (T (-1)) := by rw [Units.inv_mul, _root_.one_mul]
  induction e using Int.induction_on with
  | zero => simp
  | succ i ih =>
    rw [zpow_add_one, Units.val_mul, ih, hval, ← map_mul, ← T_add]
  | pred i ih =>
    rw [zpow_sub_one, Units.val_mul, ih, hinv, ← map_mul, ← T_add, ← sub_eq_add_neg]

private theorem cUnit_zpow {S : Over (Spec (.of k))} (t : S ⟶ gmOver k) (e : ℤ) :
    (((cUnit t) ^ e : Γ(S.left, ⊤)ˣ) : Γ(S.left, ⊤)) =
      t.left.appTop ((Scheme.ΓSpecIso (.of k[T;T⁻¹])).inv (T e)) :=
  T_zpow_unit (t.left.appTop.hom.comp (Scheme.ΓSpecIso (.of k[T;T⁻¹])).inv.hom) e

private theorem restrict_clause (U : Z.affineOpens) (e : ℤ) (g : Γ(Z, U.1))
    (hm : (AddMonoidAlgebra.single (-e) g : Γ(Z, U.1)[T;T⁻¹]) ∈ reesAlg K d U)
    (O : (gmOver k ⊗ reesOver p K d).left.Opens)
    (h1 : O ≤ smulMor p K d ⁻¹ᵁ (yπ p K d ⁻¹ᵁ U.1))
    (h2 : O ≤ (snd (gmOver k) (reesOver p K d)).left ⁻¹ᵁ (yπ p K d ⁻¹ᵁ U.1)) :
    (smulMor p K d).appLE (yπ p K d ⁻¹ᵁ U.1) O h1
      (θA p K d U ⟨AddMonoidAlgebra.single (-e) g, hm⟩) =
      (((gmOver k ⊗ reesOver p K d).left).presheaf.map (homOfLE (le_top : O ≤ ⊤)).op
        ((fst (gmOver k) (reesOver p K d)).left.appTop
          ((Scheme.ΓSpecIso (.of k[T;T⁻¹])).inv (T e)))) *
      @id Γ((gmOver k ⊗ reesOver p K d).left, O)
        ((snd (gmOver k) (reesOver p K d)).left.appLE (yπ p K d ⁻¹ᵁ U.1) O h2
          (θA p K d U ⟨AddMonoidAlgebra.single (-e) g, hm⟩)) := by
  have hO : O ≤ qU p K d (snd (gmOver k) (reesOver p K d)).left U.1 := h2
  unfold smulMor at h1 ⊢
  rw [actMorU_mono_Q p K d (snd (gmOver k) (reesOver p K d)).left
    (cUnit (fst (gmOver k) (reesOver p K d))) U (-e) g hm hO h1 h2, neg_neg]
  congr 1
  have := cUnit_zpow (fst (gmOver k) (reesOver p K d)) e
  rw [← this, ← map_zpow]
  rfl

end Final

end MMP.ReesSpec

end ReesSpectrumAux

@[expose] public section

open CategoryTheory MonoidalCategory CartesianMonoidalCategory AlgebraicGeometry LaurentPolynomial

universe u

namespace MMP

open MMP.ReesSpec in
/-- The relative spectrum of the Rees algebra `A(J)` of `J = K^{1/d}` exists, with its section
`s̃` and the `𝔾ₘ`-action given by the grading: there are an affine morphism `π : Y ⟶ Z`, a global
section `s̃` of `Y` and an action `a` of `𝔾ₘ = Spec k[λ, λ⁻¹]` on the `k`-scheme `Y` with
`π ∘ a = π ∘ pr`, such that over every affine open `U` of `Z` there is an isomorphism
`j : π⁻¹(U) ≅ Spec A(J)(U)` over `U`, pulling `s = T` back to `s̃` and each homogeneous element
`g s^{-e}` of degree `e` back to a section `x` with `a^*(x) = λ^e · pr^*(x)`. -/
@[mmp "lem_tzn1_al_smooth_pullback_defined_rees_spectrum"]
public theorem exists_relativeSpec_weightedReesAlgebra {k : Type u} [Field k] {Z : Scheme.{u}}
    (p : Z ⟶ Spec (.of k)) (K : Z.IdealSheafData) (d : ℕ) :
    ∃ (Y : Scheme.{u}) (π : Y ⟶ Z) (_ : IsAffineHom π) (s : Γ(Y, ⊤))
      (act : ModObj ((Spec (.of k[T;T⁻¹])).asOver (Spec (.of k))) (Over.mk (π ≫ p))),
      act.smul.left ≫ π =
        (snd ((Spec (.of k[T;T⁻¹])).asOver (Spec (.of k))) (Over.mk (π ≫ p))).left ≫ π ∧
      ∀ U : Z.affineOpens,
        let A := Algebra.adjoin Γ(Z, U) (weightedReesAlgebra K d U : Set Γ(Z, U)[T;T⁻¹])
        ∃ (j : (π ⁻¹ᵁ U).toScheme ⟶ Spec (.of A)) (_ : IsIso j),
          π ∣_ U ≫ U.2.isoSpec.hom = j ≫ Spec.map (CommRingCat.ofHom (algebraMap Γ(Z, U) A)) ∧
          (∃ x : A, (x : Γ(Z, U)[T;T⁻¹]) = T 1 ∧
            j.appTop ((Scheme.ΓSpecIso (.of A)).inv x) = (π ⁻¹ᵁ U).ι.appTop s) ∧
          ∀ (e : ℤ) (g : Γ(Z, U)) (x : A), (x : Γ(Z, U)[T;T⁻¹]) = C g * T (-e) →
            let a := act.smul.left
            let pr := (snd ((Spec (.of k[T;T⁻¹])).asOver (Spec (.of k)))
              (Over.mk (π ≫ p))).left
            let χ := (fst ((Spec (.of k[T;T⁻¹])).asOver (Spec (.of k)))
              (Over.mk (π ≫ p))).left.appTop ((Scheme.ΓSpecIso (.of k[T;T⁻¹])).inv (T e))
            let y := (π ⁻¹ᵁ U).topIso.hom (j.appTop ((Scheme.ΓSpecIso (.of A)).inv x))
            let O := a ⁻¹ᵁ (π ⁻¹ᵁ U) ⊓ pr ⁻¹ᵁ (π ⁻¹ᵁ U)
            (a.app _ y |_ O) = (χ |_ O) * (pr.app _ y |_ O) := by
  refine ⟨ySch p K d, yπ p K d, inferInstance, sY p K d, reesModObj p K d, ?_, fun U => ?_⟩
  · exact actMorU_comp_π p K d _ _
  · refine ⟨jU p K d U, inferInstance, jU_comp p K d U, sY_spec p K d U, ?_⟩
    intro e g x hx
    have hx' : (x : Γ(Z, U.1)[T;T⁻¹]) = AddMonoidAlgebra.single (-e) g := by
      rw [hx, single_eq_C_mul_T]
    have hm : (AddMonoidAlgebra.single (-e) g : Γ(Z, U.1)[T;T⁻¹]) ∈ reesAlg K d U := hx' ▸ x.2
    have hxeq : x = ⟨AddMonoidAlgebra.single (-e) g, hm⟩ := Subtype.ext hx'
    have hy : (yπ p K d ⁻¹ᵁ U.1).topIso.hom
        ((jU p K d U).appTop ((Scheme.ΓSpecIso (.of (reesAlg K d U))).inv x)) = θA p K d U x :=
      jU_topIso p K d U x
    intro a pr χ y O
    have e1 : O ≤ smulMor p K d ⁻¹ᵁ (yπ p K d ⁻¹ᵁ U.1) := inf_le_left
    have e2 : O ≤ (snd (gmOver k) (reesOver p K d)).left ⁻¹ᵁ (yπ p K d ⁻¹ᵁ U.1) := inf_le_right
    have key := restrict_clause p K d U e g hm O e1 e2
    have hy' : y = θA p K d U ⟨AddMonoidAlgebra.single (-e) g, hm⟩ := by
      rw [← hxeq]; exact hy
    show (smulMor p K d).appLE (yπ p K d ⁻¹ᵁ U.1) O e1 y = _
    rw [hy']
    exact key

end MMP

end
