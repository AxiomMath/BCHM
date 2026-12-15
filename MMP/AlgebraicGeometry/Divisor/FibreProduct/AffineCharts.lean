module
public import MMP.Attr
public import Mathlib.AlgebraicGeometry.Limits
public import Mathlib.CategoryTheory.EffectiveEpi.Comp
public import Mathlib.CategoryTheory.ExtremalEpi
public import Mathlib.Combinatorics.Quiver.ReflQuiver
public import Mathlib.RingTheory.Henselian
public import Mathlib.RingTheory.PiTensorProduct
public import Mathlib.RingTheory.RegularLocalRing.Defs
public import Mathlib.RingTheory.SimpleRing.Principal

/-!
# Affine charts of a fibre product over a field

Let `κ` be a field and `Y i ⟶ Spec κ` (`i : ι`, `ι` finite) a finite family of `κ`-schemes, with
fibre product `W = ∏_κ Y i`, the wide pullback, and projections `p_i : W ⟶ Y i`. For affine opens
`U i ⊆ Y i` the open `U_W = ⋂ᵢ pᵢ⁻¹(U i)` of `W` is the fibre product of the `U i`, hence affine
with ring of sections `⨂_κ Γ(Y i, U i)`: the map `a₁ ⊗ ⋯ ⊗ a_s ↦ ∏ᵢ pᵢ^* aᵢ` is an isomorphism
of `κ`-algebras. If every `U i` is non-empty, the tensor product of the non-zero `κ`-algebras
`Γ(Y i, U i)` is non-zero, so `U_W` is non-empty.

## Main results

* `AlgebraicGeometry.nonempty_isAffineOpen_and_exists_algEquiv_piTensorProduct_iInf_preimage`:
  the statement above.

## Implementation notes

* The fibre product is `Limits.widePullback (Spec κ) Y f`, with projections
  `Limits.WidePullback.π f i` and structure morphism `Limits.WidePullback.base f`; for the
  fibre power of a single `g : Z ⟶ Spec κ` take `Y = fun _ : Fin s => Z` and `f = fun _ => g`.
* The `κ`-algebra structures on `Γ(Y i, U i)` and `Γ(W, U_W)` are those of the ring maps
  `κ ≅ Γ(Spec κ, ⊤) ⟶ Γ(-, -)` induced by `f i` and by the structure morphism.
* The pull-back `pᵢ^* aᵢ`, restricted to `U_W`, is `(WidePullback.π f i).appLE (U i) U_W _ aᵢ`.
* The source states this for the fibre power of a normal integral proper `κ`-scheme whose power
  is normal and integral with dominant projections; none of these hypotheses is needed, and the
  factors may differ. For `ι` empty, `U_W = W = Spec κ` and both sides are `κ`.

## References

* [F. Ambro, *Shokurov's boundary property*][Ambro2004], §2
-/

@[expose] public section

universe u

open CategoryTheory CategoryTheory.Limits
open scoped TensorProduct

namespace AlgebraicGeometry

private theorem exists_algHom_piTensorProduct {κ : Type*} [CommSemiring κ] {ι : Type*} [Fintype ι]
    {A : ι → Type*} [∀ i, CommSemiring (A i)] [∀ i, Algebra κ (A i)]
    {S : Type*} [CommSemiring S] [Algebra κ S] (g : ∀ i, A i →ₐ[κ] S) :
    ∃ φ : (⨂[κ] i, A i) →ₐ[κ] S, ∀ a : ∀ i, A i, φ (⨂ₜ[κ] i, a i) = ∏ i, g i (a i) := by
  classical
  let M : MultilinearMap κ A S :=
    (MultilinearMap.mkPiAlgebra κ ι S).compLinearMap fun i => (g i).toLinearMap
  have hM : ∀ a, M a = ∏ i, g i (a i) := fun a => by simp [M]
  refine ⟨PiTensorProduct.liftAlgHom M ?_ ?_, fun a => ?_⟩
  · simp [hM]
  · intro x y
    simp [hM, Finset.prod_mul_distrib]
  · simp [PiTensorProduct.liftAlgHom_apply, hM]

private theorem tprod_eq_prod_single {κ : Type*} [CommSemiring κ] {ι : Type*} [Fintype ι]
    {A : ι → Type*} [∀ i, CommSemiring (A i)] [∀ i, Algebra κ (A i)] [DecidableEq ι]
    (a : ∀ i, A i) :
    (⨂ₜ[κ] i, a i) = ∏ i, PiTensorProduct.singleAlgHom (R := κ) (A := A) i (a i) := by
  have : a = ∏ i, Pi.mulSingle i (a i) := (Finset.univ_prod_mulSingle a).symm
  conv_lhs => rw [this]
  have h := map_prod (PiTensorProduct.tprodMonoidHom κ (A := A)) (fun i => Pi.mulSingle i (a i))
    Finset.univ
  simp only [PiTensorProduct.tprodMonoidHom_apply] at h
  rw [h]
  simp [PiTensorProduct.singleAlgHom_apply]

private theorem nontrivial_piTensorProduct {κ : Type*} [Field κ] {ι : Type*} [Fintype ι]
    {A : ι → Type*} [∀ i, CommRing (A i)] [∀ i, Algebra κ (A i)] [∀ i, Nontrivial (A i)] :
    Nontrivial (⨂[κ] i, A i) := by
  classical
  have : ∀ i, ∃ l : A i →ₗ[κ] κ, l 1 = 1 := by
    intro i
    obtain ⟨l, hl⟩ := LinearMap.exists_leftInverse_of_injective (Algebra.linearMap κ (A i))
      (LinearMap.ker_eq_bot.2 (algebraMap κ (A i)).injective)
    refine ⟨l, ?_⟩
    have := LinearMap.congr_fun hl 1
    simpa using this
  choose l hl using this
  let M : MultilinearMap κ A κ :=
    (MultilinearMap.mkPiAlgebra κ ι κ).compLinearMap l
  refine ⟨⟨0, 1, fun h => ?_⟩⟩
  have h1 := congrArg (PiTensorProduct.lift M) h
  have : (1 : ⨂[κ] i, A i) = PiTensorProduct.tprod κ (fun _ => 1) := PiTensorProduct.one_def
  rw [this] at h1
  simp [M, hl] at h1

private theorem algHom_piTensorProduct_eq_id {κ : Type*} [CommSemiring κ] {ι : Type*} [Fintype ι]
    {A : ι → Type*} [∀ i, CommSemiring (A i)] [∀ i, Algebra κ (A i)] [DecidableEq ι]
    (ρ : (⨂[κ] i, A i) →ₐ[κ] (⨂[κ] i, A i))
    (h : ∀ i a, ρ (PiTensorProduct.singleAlgHom i a) = PiTensorProduct.singleAlgHom i a) :
    ρ = AlgHom.id κ _ := by
  have : ρ.toLinearMap = LinearMap.id := by
    apply PiTensorProduct.ext
    refine MultilinearMap.ext fun a => ?_
    simp only [LinearMap.compMultilinearMap_apply, AlgHom.toLinearMap_apply, LinearMap.id_coe,
      id_eq]
    rw [tprod_eq_prod_single a, map_prod]
    simp only [h]
  exact AlgHom.ext fun x => by simpa using LinearMap.congr_fun this x

private theorem apply_singleAlgHom_of_tprod {κ : Type*} [CommSemiring κ] {ι : Type*} [Fintype ι]
    [DecidableEq ι] {A : ι → Type*} [∀ i, CommSemiring (A i)] [∀ i, Algebra κ (A i)]
    {S : Type*} [CommSemiring S] [Algebra κ S] (φ : (⨂[κ] i, A i) →ₐ[κ] S) (g : ∀ i, A i →+* S)
    (hφ : ∀ a : ∀ i, A i, φ (⨂ₜ[κ] i, a i) = ∏ i, g i (a i)) (i : ι) (a : A i) :
    φ (PiTensorProduct.singleAlgHom i a) = g i a := by
  rw [PiTensorProduct.singleAlgHom_apply]
  refine Eq.trans ?_ ((hφ (Pi.mulSingle i a)).trans ?_)
  · rfl
  · rw [Finset.prod_eq_single i]
    · simp
    · intro j _ hj
      simp [Pi.mulSingle_eq_of_ne hj]
    · simp

private theorem toSpecΓ_SpecMap_appLE_fromSpec {X Y : Scheme} (r : X ⟶ Y) {U : Y.Opens}
    (hU : IsAffineOpen U) (V : X.Opens) (e : V ≤ r ⁻¹ᵁ U) :
    V.toSpecΓ ≫ Spec.map (r.appLE U V e) ≫ hU.fromSpec = V.ι ≫ r := by
  rw [Scheme.Opens.toSpecΓ_SpecMap_appLE_assoc, hU.toSpecΓ_fromSpec]
  exact Scheme.Hom.resLE_comp_ι r e

private theorem bijective_of_isIso_spec_map {A B : Type u} [CommRing A] [CommRing B] (φ : A →+* B)
    (h : IsIso (Spec.map (CommRingCat.ofHom φ))) : Function.Bijective φ := by
  haveI : IsIso (Scheme.Spec.map (CommRingCat.ofHom φ).op) := h
  have := Spec.fullyFaithful.isIso_of_isIso_map (f := (CommRingCat.ofHom φ).op)
  have : IsIso (CommRingCat.ofHom φ) := (inferInstance : IsIso (CommRingCat.ofHom φ).op.unop)
  exact ConcreteCategory.bijective_of_isIso (CommRingCat.ofHom φ)

private theorem isAffineOpen_and_bijective_of_isIso {X : Scheme.{u}} (V : X.Opens)
    {A : Type u} [CommRing A] (φ : A →+* Γ(X, V))
    (h : IsIso (V.toSpecΓ ≫ Spec.map (CommRingCat.ofHom φ))) :
    IsAffineOpen V ∧ Function.Bijective φ := by
  have hAff : IsAffineOpen V := IsAffine.of_isIso (V.toSpecΓ ≫ Spec.map (CommRingCat.ofHom φ))
  have hiso1 : IsIso V.toSpecΓ :=
    ⟨⟨hAff.isoSpec.inv, hAff.toSpecΓ_isoSpec_inv, hAff.isoSpec_inv_toSpecΓ⟩⟩
  have hiso2 : IsIso (Spec.map (CommRingCat.ofHom φ)) := by
    have : Spec.map (CommRingCat.ofHom φ) =
        inv V.toSpecΓ ≫ (V.toSpecΓ ≫ Spec.map (CommRingCat.ofHom φ)) := by simp
    rw [this]
    infer_instance
  exact ⟨hAff, bijective_of_isIso_spec_map φ hiso2⟩

section Chart

variable {κ : Type u} [Field κ] {ι : Type} [Fintype ι] {Y : ι → Scheme.{u}}
  (f : ∀ i, Y i ⟶ Spec (.of κ)) (U : ∀ i, (Y i).Opens)

/-- The open `⨅ i, pᵢ⁻¹ᵁ U i` of the fibre product. -/
private noncomputable abbrev chartOpen : (widePullback (Spec (.of κ)) Y f : Scheme.{u}).Opens :=
  ⨅ i, WidePullback.π f i ⁻¹ᵁ U i

/-- The structure ring map `Γ(Spec κ, ⊤) ⟶ B` of a `κ`-algebra. -/
private noncomputable abbrev structRingMap (B : Type u) [CommRing B] [Algebra κ B] :
    Γ(Spec (.of κ), ⊤) ⟶ CommRingCat.of B :=
  (Scheme.ΓSpecIso (.of κ)).hom ≫ CommRingCat.ofHom (algebraMap κ B)

private theorem appLE_comp_psi (hU : ∀ i, IsAffineOpen (U i)) [∀ i, Algebra κ Γ(Y i, U i)]
    (hA : ∀ i, algebraMap κ Γ(Y i, U i) =
      ((Scheme.ΓSpecIso (.of κ)).inv ≫ (f i).appLE ⊤ (U i) le_top).hom)
    {B : Type u} [CommRing B] [Algebra κ B] (ψ : ∀ i, Γ(Y i, U i) →ₐ[κ] B) (i : ι) :
    (f i).appLE ⊤ (U i) le_top ≫ CommRingCat.ofHom (ψ i).toRingHom = structRingMap B := by
  rw [← cancel_epi (Scheme.ΓSpecIso (.of κ)).inv]
  ext r
  have := congrArg (fun φ => ψ i (φ r)) (hA i)
  simpa using this.symm

private theorem exists_lift (hU : ∀ i, IsAffineOpen (U i)) [∀ i, Algebra κ Γ(Y i, U i)]
    (hA : ∀ i, algebraMap κ Γ(Y i, U i) =
      ((Scheme.ΓSpecIso (.of κ)).inv ≫ (f i).appLE ⊤ (U i) le_top).hom)
    {B : Type u} [CommRing B] [Algebra κ B] (ψ : ∀ i, Γ(Y i, U i) →ₐ[κ] B) :
    ∃ g : Spec (.of B) ⟶ (widePullback (Spec (.of κ)) Y f : Scheme.{u}),
      (∀ i, g ≫ WidePullback.π f i =
        Spec.map (CommRingCat.ofHom (ψ i).toRingHom) ≫ (hU i).fromSpec) ∧
      g ≫ WidePullback.base f = Spec.map (structRingMap B) ≫
        (isAffineOpen_top (Spec (.of κ))).fromSpec := by
  have hq : ∀ i, (Spec.map (CommRingCat.ofHom (ψ i).toRingHom) ≫ (hU i).fromSpec) ≫ f i =
      Spec.map (structRingMap B) ≫ (isAffineOpen_top (Spec (.of κ))).fromSpec := by
    intro i
    rw [Category.assoc, ← IsAffineOpen.SpecMap_appLE_fromSpec (f i) (isAffineOpen_top _) (hU i)
      (by simp), ← Spec.map_comp_assoc, appLE_comp_psi f U hU hA ψ i]
  exact ⟨WidePullback.lift _ _ hq, fun i => WidePullback.lift_π _ _ _ hq i,
    WidePullback.lift_base _ _ _ hq⟩

private theorem appLE_comp_appLE_pi (i : ι) :
    (f i).appLE ⊤ (U i) le_top ≫
      (WidePullback.π f i).appLE (U i) (chartOpen f U) (iInf_le _ i) =
    (WidePullback.base f).appLE ⊤ (chartOpen f U) le_top := by
  have hh : ∀ {a b : (widePullback (Spec (.of κ)) Y f : Scheme.{u}) ⟶ Spec (.of κ)} (h : a = b)
      (e : chartOpen f U ≤ a ⁻¹ᵁ ⊤) (e' : chartOpen f U ≤ b ⁻¹ᵁ ⊤),
      a.appLE ⊤ (chartOpen f U) e = b.appLE ⊤ (chartOpen f U) e' := by
    rintro a b rfl e e'; rfl
  exact (Scheme.Hom.appLE_comp_appLE (WidePullback.π f i) (f i) ⊤ (U i) (chartOpen f U) le_top
    (iInf_le _ i)).trans (hh (WidePullback.π_arrow f i) _ _)

private theorem exists_phi (hU : ∀ i, IsAffineOpen (U i)) [∀ i, Algebra κ Γ(Y i, U i)]
    [Algebra κ Γ(widePullback (Spec (.of κ)) Y f, chartOpen f U)]
    (hA : ∀ i, algebraMap κ Γ(Y i, U i) =
      ((Scheme.ΓSpecIso (.of κ)).inv ≫ (f i).appLE ⊤ (U i) le_top).hom)
    (hW : algebraMap κ Γ(widePullback (Spec (.of κ)) Y f, chartOpen f U) =
      ((Scheme.ΓSpecIso (.of κ)).inv ≫ (WidePullback.base f).appLE ⊤ (chartOpen f U) le_top).hom) :
    ∃ φ : (⨂[κ] i, Γ(Y i, U i)) →ₐ[κ] Γ(widePullback (Spec (.of κ)) Y f, chartOpen f U),
      (∀ a : ∀ i, Γ(Y i, U i), φ (⨂ₜ[κ] i, a i) =
        ∏ i, (WidePullback.π f i).appLE (U i) (chartOpen f U) (iInf_le _ i) (a i)) := by
  let g : ∀ i, Γ(Y i, U i) →ₐ[κ] Γ(widePullback (Spec (.of κ)) Y f, chartOpen f U) := fun i =>
    { ((WidePullback.π f i).appLE (U i) (chartOpen f U) (iInf_le _ i)).hom with
      commutes' := fun r => by
        have := congrArg (fun φ => ((Scheme.ΓSpecIso (.of κ)).inv ≫ φ).hom r)
          (appLE_comp_appLE_pi f U i)
        simp only [← Category.assoc, CommRingCat.hom_comp, RingHom.comp_apply] at this
        have e1 : algebraMap κ Γ(Y i, U i) r = ((f i).appLE ⊤ (U i) le_top).hom
            ((Scheme.ΓSpecIso (.of κ)).inv.hom r) := congrArg (fun φ => φ r) (hA i)
        have e2 : algebraMap κ Γ(widePullback (Spec (.of κ)) Y f, chartOpen f U) r =
            ((WidePullback.base f).appLE ⊤ (chartOpen f U) le_top).hom
              ((Scheme.ΓSpecIso (.of κ)).inv.hom r) := congrArg (fun φ => φ r) hW
        show ((WidePullback.π f i).appLE (U i) (chartOpen f U) (iInf_le _ i)).hom
          (algebraMap κ Γ(Y i, U i) r) = algebraMap κ _ r
        rw [e1, e2]
        exact this }
  exact exists_algHom_piTensorProduct g

private theorem range_subset_range_chartOpen (hU : ∀ i, IsAffineOpen (U i)) {T : Scheme.{u}}
    (g : T ⟶ (widePullback (Spec (.of κ)) Y f : Scheme.{u})) (k : ∀ i, T ⟶ Spec Γ(Y i, U i))
    (hg : ∀ i, g ≫ WidePullback.π f i = k i ≫ (hU i).fromSpec) :
    Set.range g ⊆ Set.range (chartOpen f U).ι := by
  rw [Scheme.Opens.range_ι]
  rintro _ ⟨x, rfl⟩
  rw [SetLike.mem_coe, ← SetLike.mem_coe, TopologicalSpace.Opens.coe_iInf]
  simp only [Set.mem_iInter]
  intro i
  rw [Scheme.Hom.coe_preimage, Set.mem_preimage]
  have : (WidePullback.π f i) (g x) = (hU i).fromSpec (k i x) := by
    rw [← Scheme.Hom.comp_apply, hg i]
    rfl
  rw [this, ← (hU i).range_fromSpec]
  exact ⟨_, rfl⟩

private theorem eq_id_of_comp_singleAlgHom_eq [DecidableEq ι] {A : ι → Type u}
    [∀ i, CommRing (A i)] [∀ i, Algebra κ (A i)]
    (ρ : CommRingCat.of (⨂[κ] i, A i) ⟶ CommRingCat.of (⨂[κ] i, A i))
    (h₁ : ∀ i, CommRingCat.ofHom (PiTensorProduct.singleAlgHom (R := κ) (A := A) i).toRingHom ≫ ρ =
      CommRingCat.ofHom (PiTensorProduct.singleAlgHom (R := κ) (A := A) i).toRingHom)
    (h₂ : structRingMap (κ := κ) (⨂[κ] i, A i) ≫ ρ = structRingMap (κ := κ) (⨂[κ] i, A i)) :
    ρ = 𝟙 _ := by
  let ρ' : (⨂[κ] i, A i) →ₐ[κ] (⨂[κ] i, A i) :=
    { ρ.hom with
      commutes' := fun r => by
        have := congrArg (fun φ => φ.hom ((Scheme.ΓSpecIso (.of κ)).inv.hom r)) h₂
        simpa using this }
  have h₃ : ρ' = AlgHom.id κ _ := algHom_piTensorProduct_eq_id ρ' fun i a =>
    congrArg (fun φ => φ.hom a) (h₁ i)
  exact CommRingCat.hom_ext (RingHom.ext fun x =>
    congrArg (fun φ : (⨂[κ] i, A i) →ₐ[κ] (⨂[κ] i, A i) => φ x) h₃)

private theorem eq_id_of_comp_fromSpec_eq [DecidableEq ι] (hU : ∀ i, IsAffineOpen (U i))
    [∀ i, Algebra κ Γ(Y i, U i)]
    (e : Spec (.of (⨂[κ] i, Γ(Y i, U i))) ⟶ Spec (.of (⨂[κ] i, Γ(Y i, U i))))
    (hmt : e ≫ (Spec.map (structRingMap (κ := κ) (⨂[κ] i, Γ(Y i, U i))) ≫
        (isAffineOpen_top (Spec (.of κ))).fromSpec) =
      Spec.map (structRingMap (κ := κ) (⨂[κ] i, Γ(Y i, U i))) ≫
        (isAffineOpen_top (Spec (.of κ))).fromSpec)
    (hmq : ∀ i, e ≫ (Spec.map (CommRingCat.ofHom
        (PiTensorProduct.singleAlgHom (R := κ) (A := fun i => Γ(Y i, U i)) i).toRingHom) ≫
        (hU i).fromSpec) = Spec.map (CommRingCat.ofHom
        (PiTensorProduct.singleAlgHom (R := κ) (A := fun i => Γ(Y i, U i)) i).toRingHom) ≫
        (hU i).fromSpec) :
    e = 𝟙 _ := by
  obtain ⟨ρ', hρ'⟩ := Spec.fullyFaithful.map_surjective e
  let ρ : CommRingCat.of (⨂[κ] i, Γ(Y i, U i)) ⟶ CommRingCat.of (⨂[κ] i, Γ(Y i, U i)) :=
    ρ'.unop
  have hρ : Spec.map ρ = e := hρ'
  rw [← hρ] at hmt hmq ⊢
  have h1 : ∀ i, CommRingCat.ofHom
      (PiTensorProduct.singleAlgHom (R := κ) (A := fun i => Γ(Y i, U i)) i).toRingHom ≫ ρ =
      CommRingCat.ofHom
      (PiTensorProduct.singleAlgHom (R := κ) (A := fun i => Γ(Y i, U i)) i).toRingHom := by
    intro i
    have := hmq i
    rw [← Spec.map_comp_assoc] at this
    exact Spec.map_injective ((cancel_mono _).1 this)
  have h2 : structRingMap (κ := κ) (⨂[κ] i, Γ(Y i, U i)) ≫ ρ =
      structRingMap (κ := κ) (⨂[κ] i, Γ(Y i, U i)) := by
    rw [← Spec.map_comp_assoc] at hmt
    exact Spec.map_injective ((cancel_mono _).1 hmt)
  rw [eq_id_of_comp_singleAlgHom_eq ρ h1 h2, Spec.map_id]

private theorem chart_core (hU : ∀ i, IsAffineOpen (U i)) (hnt : ∀ i, Nontrivial Γ(Y i, U i))
    [∀ i, Algebra κ Γ(Y i, U i)]
    [Algebra κ Γ(widePullback (Spec (.of κ)) Y f, chartOpen f U)]
    (hA : ∀ i, algebraMap κ Γ(Y i, U i) =
      ((Scheme.ΓSpecIso (.of κ)).inv ≫ (f i).appLE ⊤ (U i) le_top).hom)
    (hW : algebraMap κ Γ(widePullback (Spec (.of κ)) Y f, chartOpen f U) =
      ((Scheme.ΓSpecIso (.of κ)).inv ≫ (WidePullback.base f).appLE ⊤ (chartOpen f U) le_top).hom) :
    ((chartOpen f U : Set (widePullback (Spec (.of κ)) Y f : Scheme.{u})).Nonempty ∧
    IsAffineOpen (chartOpen f U) ∧
    ∃ e : (⨂[κ] i, Γ(Y i, U i)) ≃ₐ[κ] Γ(widePullback (Spec (.of κ)) Y f, chartOpen f U),
      ∀ a : ∀ i, Γ(Y i, U i), e (⨂ₜ[κ] i, a i) =
        ∏ i, (WidePullback.π f i).appLE (U i) (chartOpen f U) (iInf_le _ i) (a i)) := by
  classical
  obtain ⟨φ, hφ⟩ := exists_phi f U hU hA hW
  have hφψ : ∀ i (a : Γ(Y i, U i)), φ (PiTensorProduct.singleAlgHom i a) =
      (WidePullback.π f i).appLE (U i) (chartOpen f U) (iInf_le _ i) a := fun i a =>
    apply_singleAlgHom_of_tprod φ
      (fun i => ((WidePullback.π f i).appLE (U i) (chartOpen f U) (iInf_le _ i)).hom) hφ i a
  obtain ⟨g, hgπ, hgb⟩ := exists_lift f U hU hA
    (fun j => PiTensorProduct.singleAlgHom (R := κ) (A := fun i => Γ(Y i, U i)) j)
  have hψφ : ∀ i, CommRingCat.ofHom
      (PiTensorProduct.singleAlgHom (R := κ) (A := fun i => Γ(Y i, U i)) i).toRingHom ≫
        CommRingCat.ofHom φ.toRingHom =
      (WidePullback.π f i).appLE (U i) (chartOpen f U) (iInf_le _ i) := by
    intro i
    ext a
    exact hφψ i a
  have hcφ : structRingMap (κ := κ) (⨂[κ] i, Γ(Y i, U i)) ≫ CommRingCat.ofHom φ.toRingHom =
      (WidePullback.base f).appLE ⊤ (chartOpen f U) le_top := by
    rw [← cancel_epi (Scheme.ΓSpecIso (.of κ)).inv]
    ext r
    have := congrArg (fun φ => φ r) hW
    simpa using this
  let h : (chartOpen f U).toScheme ⟶ Spec (.of (⨂[κ] i, Γ(Y i, U i))) :=
    (chartOpen f U).toSpecΓ ≫ Spec.map (CommRingCat.ofHom φ.toRingHom)
  have E1a : ∀ i, h ≫ (Spec.map (CommRingCat.ofHom
      (PiTensorProduct.singleAlgHom (R := κ) (A := fun i => Γ(Y i, U i)) i).toRingHom) ≫
        (hU i).fromSpec) = (chartOpen f U).ι ≫ WidePullback.π f i := by
    intro i
    simp only [h, Category.assoc]
    rw [← Spec.map_comp_assoc, hψφ i]
    exact toSpecΓ_SpecMap_appLE_fromSpec _ (hU i) _ _
  have E1b : h ≫ (Spec.map (structRingMap (κ := κ) (⨂[κ] i, Γ(Y i, U i))) ≫
      (isAffineOpen_top (Spec (.of κ))).fromSpec) = (chartOpen f U).ι ≫ WidePullback.base f := by
    simp only [h, Category.assoc]
    rw [← Spec.map_comp_assoc, hcφ]
    exact toSpecΓ_SpecMap_appLE_fromSpec _ (isAffineOpen_top _) _ _
  have E1 : h ≫ g = (chartOpen f U).ι :=
    WidePullback.hom_ext f _ _ (fun i => by rw [Category.assoc, hgπ, E1a])
      (by rw [Category.assoc, hgb, E1b])
  have hrange : Set.range g ⊆ Set.range (chartOpen f U).ι :=
    range_subset_range_chartOpen f U hU g _ hgπ
  let g' : Spec (.of (⨂[κ] i, Γ(Y i, U i))) ⟶ (chartOpen f U).toScheme :=
    IsOpenImmersion.lift (chartOpen f U).ι g hrange
  have hg' : g' ≫ (chartOpen f U).ι = g := IsOpenImmersion.lift_fac _ _ _
  have E2 : g' ≫ h = 𝟙 _ := eq_id_of_comp_fromSpec_eq U hU (g' ≫ h)
    (by rw [Category.assoc, E1b, ← Category.assoc, hg', hgb])
    fun i => by rw [Category.assoc, E1a, ← Category.assoc, hg', hgπ]
  have hiso : IsIso h := ⟨⟨g', (cancel_mono (chartOpen f U).ι).1
    (by rw [Category.assoc, hg', E1, Category.id_comp]), E2⟩⟩
  obtain ⟨hAff, hbij⟩ := isAffineOpen_and_bijective_of_isIso (chartOpen f U) φ.toRingHom hiso
  refine ⟨?_, hAff, AlgEquiv.ofBijective φ hbij, fun a => ?_⟩
  · obtain ⟨x⟩ : Nonempty (Spec (.of (⨂[κ] i, Γ(Y i, U i)))) := by
      haveI : ∀ i, Nontrivial Γ(Y i, U i) := hnt
      haveI := nontrivial_piTensorProduct (κ := κ) (A := fun i => Γ(Y i, U i))
      exact inferInstance
    exact ⟨g x, by simpa using hrange ⟨x, rfl⟩⟩
  · exact hφ a

end Chart

/-- **Affine charts of a fibre product over a field.** Let `f i : Y i ⟶ Spec κ` be a finite family
of `κ`-schemes with fibre product `W = widePullback (Spec κ) Y f` and projections `pᵢ`. For
non-empty affine opens `U i ⊆ Y i`, the open `U_W = ⨅ i, pᵢ⁻¹ᵁ U i` of `W` is non-empty and
affine, and there is an isomorphism of `κ`-algebras `⨂[κ] i, Γ(Y i, U i) ≃ₐ[κ] Γ(W, U_W)` sending
`⨂ₜ i, aᵢ` to `∏ i, pᵢ^* aᵢ`. -/
@[mmp "lem_msp_power_rank_one_product_affine_chart"]
public theorem nonempty_isAffineOpen_and_exists_algEquiv_piTensorProduct_iInf_preimage
    {κ : Type u} [Field κ] {ι : Type} [Fintype ι] {Y : ι → Scheme.{u}}
    (f : ∀ i, Y i ⟶ Spec (.of κ)) (U : ∀ i, (Y i).Opens) (hU : ∀ i, IsAffineOpen (U i))
    (hne : ∀ i, (U i : Set (Y i)).Nonempty) :
    let UW : (widePullback (Spec (.of κ)) Y f : Scheme.{u}).Opens :=
      ⨅ i, WidePullback.π f i ⁻¹ᵁ U i
    (UW : Set (widePullback (Spec (.of κ)) Y f : Scheme.{u})).Nonempty ∧ IsAffineOpen UW ∧
    letI : ∀ i, Algebra κ Γ(Y i, U i) := fun i =>
      ((Scheme.ΓSpecIso (.of κ)).inv ≫ (f i).appLE ⊤ (U i) le_top).hom.toAlgebra
    letI : Algebra κ Γ(widePullback (Spec (.of κ)) Y f, UW) :=
      ((Scheme.ΓSpecIso (.of κ)).inv ≫ (WidePullback.base f).appLE ⊤ UW le_top).hom.toAlgebra
    ∃ e : (⨂[κ] i, Γ(Y i, U i)) ≃ₐ[κ] Γ(widePullback (Spec (.of κ)) Y f, UW),
      ∀ a : ∀ i, Γ(Y i, U i),
        e (⨂ₜ[κ] i, a i) = ∏ i, (WidePullback.π f i).appLE (U i) UW (iInf_le _ i) (a i) := by
  intro UW
  have hnt : ∀ i, Nontrivial Γ(Y i, U i) := by
    intro i
    obtain ⟨x, hx⟩ := hne i
    rw [← (hU i).range_fromSpec] at hx
    obtain ⟨y, -⟩ := hx
    exact PrimeSpectrum.nonempty_iff_nontrivial.1 ⟨y⟩
  letI : ∀ i, Algebra κ Γ(Y i, U i) := fun i =>
    ((Scheme.ΓSpecIso (.of κ)).inv ≫ (f i).appLE ⊤ (U i) le_top).hom.toAlgebra
  letI : Algebra κ Γ(widePullback (Spec (.of κ)) Y f, UW) :=
    ((Scheme.ΓSpecIso (.of κ)).inv ≫ (WidePullback.base f).appLE ⊤ UW le_top).hom.toAlgebra
  exact chart_core f U hU hnt (fun i => rfl) rfl

end AlgebraicGeometry
