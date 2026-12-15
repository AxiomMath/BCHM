module
public import Mathlib
public import MMP.Attr
public import MMP.AlgebraicGeometry.Divisor.FibreProduct.SectionsTensorProduct
public import MMP.AlgebraicGeometry.Divisor.FibreProduct.PushforwardLocallyFree
public import MMP.AlgebraicGeometry.Morphisms.Etale.DivisorLiftAux
public import MMP.AlgebraicGeometry.Divisor.SectionAlgebra.NonPositiveSectionsAux

/-!
# Eigenspaces of the sections on a fibre power

Let `κ` be a field, `Z` a proper integral normal locally noetherian `κ`-scheme, `N` a Cartier
divisor on `Z` and `Z^s = Z ×_κ ⋯ ×_κ Z` (`s` factors), with projections `p_i`, assumed integral
and normal. Put `H = H⁰(Z, 𝒪_Z(N))` and `H^{(s)} = H⁰(Z^s, 𝒪(∑ᵢ pᵢ^* N))`, and let
`Π : H^{⊗_κ s} ≅ H^{(s)}`, `u₁ ⊗ ⋯ ⊗ u_s ↦ ∏ᵢ pᵢ^* uᵢ`, be the isomorphism of
`Mori.Divisor.exists_linearEquiv_piTensorProduct_divisorialSubmodule_sum_pullback`.

Let a monoid `G` act on `Z` by automorphisms `σ_γ` over `κ`, with `σ_1 = id`, such that
`u ↦ u ∘ σ_γ` preserves `H`, and let `χ₀ : G → κ` be a character. Then `G^s` acts on `Z^s` by
`σ^{(s)}_γ = σ_{γ_1} ×_κ ⋯ ×_κ σ_{γ_s}`, and, with `χ(γ) = χ₀(γ_1) ⋯ χ₀(γ_s)` and
`H_1 = {u ∈ H : u ∘ σ_γ = χ₀(γ) u for all γ ∈ G}`,
`{u ∈ H^{(s)} : u ∘ σ^{(s)}_γ = χ(γ) u for all γ ∈ G^s} = Π(H_1^{⊗ s})`. The main case is
`G = μ_b`, with `χ₀` the inclusion `μ_b ⊆ κ`.

## Main results

* `Mori.Divisor.mem_eigen_divisorialSubmodule_sum_pullback_iff_mem_span_prod`: an element of
  `H^{(s)}` is a `χ`-eigenvector for the action of `G^s` exactly when it lies in the `κ`-span of
  the products `∏ᵢ pᵢ^* uᵢ` with `uᵢ ∈ H_1`.

## Implementation notes

* As in `Mori.Divisor.exists_linearEquiv_piTensorProduct_divisorialSubmodule_sum_pullback`, the
  fibre power is `Limits.widePullback` of `s` copies of `g : Z ⟶ Spec κ`, with projections
  `Limits.WidePullback.π`, and `H`, `H^{(s)}` are `Mori.Divisor.divisorialSubmodule … ⊤`, read in
  the function fields; the pull-back of rational functions along a dominant morphism is
  `functionFieldMap`, and `κ` acts on the function fields through `Mori.functionFieldAlgebra`. The
  automorphism `σ^{(s)}_γ` is `Flips.widePullbackAut`.
* Since `Π` is determined by its values on pure tensors and `H_1^{⊗ s}` is spanned by the pure
  tensors `u₁ ⊗ ⋯ ⊗ u_s` with `uᵢ ∈ H_1`, the space `Π(H_1^{⊗ s})` is the `κ`-span of the
  products `∏ᵢ pᵢ^* uᵢ` with `uᵢ ∈ H_1`, and the main result describes it in that form.
* The main result holds for any monoid `G` acting with `σ_1 = id` and any character `χ₀`, not
  only for `μ_b`, and does not use a decomposition of `H` into eigenspaces: an element of
  `H^{⊗ s}` is a `χ`-eigenvector exactly when it is, factor by factor, a `χ₀`-eigenvector for the
  action of `G` on that factor, and over a field the intersection of these subspaces is
  `H_1^{⊗ s}`. That the action preserves `H` is a hypothesis.

## References

* [F. Ambro, *Shokurov's boundary property*][Ambro2004], §2
-/

@[expose] public section

universe u

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry Opposite
open scoped TensorProduct

namespace MMP.Mori.Divisor

section LinearAlgebra

variable {κ : Type*} [Field κ] {ι : Type*} [Fintype ι] [DecidableEq ι]
  {V : Type*} [AddCommGroup V] [Module κ V]

/-- Applying `f` in the `i`-th tensor slot and the identity elsewhere. -/
private noncomputable def slot (i : ι) : (V →ₗ[κ] V) →ₗ[κ]
    ((⨂[κ] _ : ι, V) →ₗ[κ] ⨂[κ] _ : ι, V) :=
  (PiTensorProduct.mapMultilinear κ (fun _ : ι => V) (fun _ : ι => V)).toLinearMap
    (fun _ => LinearMap.id) i

private theorem slot_apply (i : ι) (f : V →ₗ[κ] V) :
    slot i f = PiTensorProduct.map (Function.update (fun _ : ι => (LinearMap.id : V →ₗ[κ] V)) i f) :=
  rfl

private theorem slot_id (i : ι) : slot i (LinearMap.id : V →ₗ[κ] V) = LinearMap.id := by
  rw [slot_apply, Function.update_eq_self, PiTensorProduct.map_id]

private theorem slot_comp (i : ι) (f g : V →ₗ[κ] V) : slot i (f ∘ₗ g) = slot i f ∘ₗ slot i g := by
  rw [slot_apply, slot_apply, slot_apply, ← PiTensorProduct.map_comp]
  congr 1
  funext j
  by_cases h : j = i
  · subst h; simp
  · simp [Function.update_of_ne h]

/-- If a finite-dimensional space `V` is cut out by a family of endomorphisms, `W = ⋂ ker (L γ)`,
then a tensor killed by every slot-wise `L γ` lies in the image of `W^{⊗ ι}`. -/
private theorem mem_range_map_subtype_of_slot_eq_zero [FiniteDimensional κ V] {Γ : Type*}
    (L : Γ → V →ₗ[κ] V) (t : ⨂[κ] _ : ι, V) (ht : ∀ i γ, slot i (L γ) t = 0) :
    t ∈ LinearMap.range (PiTensorProduct.map
      (fun _ : ι => (⨅ γ, LinearMap.ker (L γ)).subtype)) := by
  classical
  set W : Submodule κ V := ⨅ γ, LinearMap.ker (L γ) with hW
  let F : Finset Γ → Submodule κ V := fun S => ⨅ γ : S, LinearMap.ker (L γ)
  obtain ⟨_, ⟨S, rfl⟩, hmin⟩ := WellFounded.has_min (wellFounded_lt (α := Submodule κ V))
    (Set.range F) ⟨F ∅, ∅, rfl⟩
  have hS : ∀ γ, F S ≤ LinearMap.ker (L γ) := by
    intro γ
    have hle : F (insert γ S) ≤ F S := le_iInf fun δ =>
      iInf_le (fun δ : (insert γ S : Finset Γ) => LinearMap.ker (L δ))
        ⟨δ.1, Finset.mem_insert_of_mem δ.2⟩
    have heq : F (insert γ S) = F S := by
      by_contra hne
      exact hmin _ ⟨insert γ S, rfl⟩ (lt_of_le_of_ne hle hne)
    rw [← heq]
    exact iInf_le (fun δ : (insert γ S : Finset Γ) => LinearMap.ker (L δ))
      ⟨γ, Finset.mem_insert_self _ _⟩
  have hWS : F S = W := le_antisymm (le_iInf hS) (le_iInf fun δ => iInf_le _ δ.1)
  let ψ : V →ₗ[κ] (S → V) := LinearMap.pi fun γ : S => L γ
  have hker : LinearMap.ker ψ = W := by
    rw [← hWS]
    exact LinearMap.ker_pi _
  obtain ⟨g, hg⟩ := LinearMap.exists_leftInverse_of_injective W.subtype (Submodule.ker_subtype W)
  have hg' : ∀ w : W, g (w : V) = w := fun w => by
    simpa using LinearMap.congr_fun hg w
  let K0 : Submodule κ V := LinearMap.ker g
  have hinj : Function.Injective (ψ ∘ₗ K0.subtype) := by
    rw [← LinearMap.ker_eq_bot, LinearMap.ker_eq_bot']
    intro k hk
    have hkW : (k : V) ∈ W := by
      rw [← hker]; exact hk
    have : g (k : V) = 0 := k.2
    have h2 := hg' ⟨k, hkW⟩
    rw [this] at h2
    have : (k : V) = 0 := by simpa using congrArg Subtype.val h2.symm
    exact Subtype.ext this
  obtain ⟨ρ0, hρ0⟩ := LinearMap.exists_leftInverse_of_injective (ψ ∘ₗ K0.subtype)
    (LinearMap.ker_eq_bot.mpr hinj)
  let p : V →ₗ[κ] V := W.subtype ∘ₗ g
  let ρ : (S → V) →ₗ[κ] V := K0.subtype ∘ₗ ρ0
  have hmemK : ∀ v, v - p v ∈ K0 := fun v => by
    show g (v - ((g v : W) : V)) = 0
    rw [map_sub, hg' (g v), sub_self]
  have hpW : ∀ v, ψ (p v) = 0 := fun v => by
    rw [← LinearMap.mem_ker, hker]; exact (g v).2
  have hA : ∀ v, ρ (ψ v) = v - p v := fun v => by
    have h1 : ψ v = ψ (v - p v) := by
      rw [map_sub, hpW, sub_zero]
    rw [h1]
    have h2 := congrArg Subtype.val (LinearMap.congr_fun hρ0 ⟨v - p v, hmemK v⟩)
    exact h2
  let ρs : S → V →ₗ[κ] V := fun γ => ρ ∘ₗ LinearMap.single κ (fun _ : S => V) γ
  have hB : (LinearMap.id - p : V →ₗ[κ] V) = ∑ γ : S, ρs γ ∘ₗ L γ := by
    ext v
    simp only [LinearMap.sub_apply, LinearMap.id_apply, LinearMap.sum_apply,
      LinearMap.comp_apply, ρs]
    rw [← hA v, ← map_sum]
    congr 1
    ext γ
    simp [ψ]
  have hz : ∀ i, slot i (LinearMap.id - p : V →ₗ[κ] V) t = 0 := by
    intro i
    rw [hB, map_sum, LinearMap.sum_apply]
    refine Finset.sum_eq_zero fun γ _ => ?_
    rw [slot_comp, LinearMap.comp_apply, ht i γ, map_zero]
  have hp : ∀ i, slot i p t = t := by
    intro i
    have := hz i
    rw [map_sub, slot_id, LinearMap.sub_apply, LinearMap.id_apply, sub_eq_zero] at this
    exact this.symm
  have hall : ∀ T : Finset ι, PiTensorProduct.map (fun j : ι => if j ∈ T then p else LinearMap.id) t
      = t := by
    intro T
    induction T using Finset.induction_on with
    | empty => simp
    | insert a T haT ih =>
      have : (fun j : ι => if j ∈ insert a T then p else (LinearMap.id : V →ₗ[κ] V)) =
          fun j => Function.update (fun _ : ι => (LinearMap.id : V →ₗ[κ] V)) a p j ∘ₗ
            (if j ∈ T then p else LinearMap.id) := by
        funext j
        by_cases hj : j = a
        · subst hj; simp [haT]
        · simp [hj, Function.update_of_ne hj]
      rw [this, PiTensorProduct.map_comp, LinearMap.comp_apply, ih]
      exact hp a
  have hfin := hall Finset.univ
  simp only [Finset.mem_univ, if_true] at hfin
  refine ⟨PiTensorProduct.map (fun _ : ι => g) t, ?_⟩
  rw [← LinearMap.comp_apply, ← PiTensorProduct.map_comp]
  exact hfin

/-- The eigenspace `{v : act γ v = χ₀ γ • v for all γ}`. -/
private def eigenSpace {G : Type*} (χ₀ : G → κ) (act : G → V →ₗ[κ] V) : Submodule κ V :=
  ⨅ γ, LinearMap.ker (act γ - χ₀ γ • LinearMap.id)

private theorem mem_eigenSpace {G : Type*} (χ₀ : G → κ) (act : G → V →ₗ[κ] V) (v : V) :
    v ∈ eigenSpace χ₀ act ↔ ∀ γ, act γ v = χ₀ γ • v := by
  simp [eigenSpace, Submodule.mem_iInf, sub_eq_zero]

private theorem map_act_map_subtype {G : Type*} (χ₀ : G → κ) (act : G → V →ₗ[κ] V)
    (γ : ι → G) (s' : ⨂[κ] _ : ι, eigenSpace χ₀ act) :
    PiTensorProduct.map (fun i => act (γ i))
        (PiTensorProduct.map (fun _ : ι => (eigenSpace χ₀ act).subtype) s') =
      (∏ i, χ₀ (γ i)) • PiTensorProduct.map (fun _ : ι => (eigenSpace χ₀ act).subtype) s' := by
  induction s' using PiTensorProduct.induction_on with
  | smul_tprod r w =>
    simp only [map_smul, PiTensorProduct.map_tprod, Submodule.subtype_apply]
    have : ∀ i, act (γ i) (w i : V) = χ₀ (γ i) • (w i : V) := fun i =>
      (mem_eigenSpace χ₀ act _).mp (w i).2 (γ i)
    simp only [this]
    rw [(PiTensorProduct.tprod κ).map_smul_univ, smul_comm]
  | add x y hx hy => rw [map_add, map_add, hx, hy, smul_add]

/-- **Eigenvectors of the diagonal action on a tensor power.** -/
private theorem eigen_iff_mem_image [FiniteDimensional κ V] {G : Type*} [Monoid G]
    {K : Type*} [AddCommGroup K] [Module κ K]
    (χ₀ : G →* κ) (act : G → V →ₗ[κ] V) (act_one : act 1 = LinearMap.id)
    (Θ : (⨂[κ] _ : ι, V) →ₗ[κ] K) (hΘ : Function.Injective Θ)
    (A : (ι → G) → K →ₗ[κ] K)
    (hA : ∀ (γ : ι → G) t, Θ (PiTensorProduct.map (fun i => act (γ i)) t) = A γ (Θ t)) (F : K) :
    (F ∈ LinearMap.range Θ ∧ ∀ γ : ι → G, A γ F = (∏ i, χ₀ (γ i)) • F) ↔
      ∃ t ∈ LinearMap.range (PiTensorProduct.map
        (fun _ : ι => (eigenSpace χ₀ act).subtype)), Θ t = F := by
  constructor
  · rintro ⟨⟨t, rfl⟩, h⟩
    have h1 : ∀ γ : ι → G, PiTensorProduct.map (fun i => act (γ i)) t = (∏ i, χ₀ (γ i)) • t := by
      intro γ
      apply hΘ
      rw [hA, h, map_smul]
    refine ⟨t, ?_, rfl⟩
    refine mem_range_map_subtype_of_slot_eq_zero
      (fun c => act c - χ₀ c • LinearMap.id) t ?_
    intro i c
    have h2 := h1 (Function.update (fun _ : ι => (1 : G)) i c)
    have e1 : (fun j => act (Function.update (fun _ : ι => (1 : G)) i c j)) =
        Function.update (fun _ : ι => (LinearMap.id : V →ₗ[κ] V)) i (act c) := by
      funext j
      by_cases hj : j = i
      · subst hj; simp
      · simp [Function.update_of_ne hj, act_one]
    have e2 : ∏ j, χ₀ (Function.update (fun _ : ι => (1 : G)) i c j) = χ₀ c := by
      rw [Finset.prod_eq_single i]
      · simp
      · intro j _ hj; simp [Function.update_of_ne hj]
      · simp
    rw [e1, e2] at h2
    rw [map_sub, map_smul, slot_id, LinearMap.sub_apply, LinearMap.smul_apply,
      LinearMap.id_apply, sub_eq_zero]
    exact h2
  · rintro ⟨t, ⟨s', rfl⟩, rfl⟩
    refine ⟨⟨_, rfl⟩, fun γ => ?_⟩
    rw [← hA, map_act_map_subtype, map_smul]

end LinearAlgebra

/-- Global sections of the sheaf of rational functions, read in the function field. -/
private noncomputable abbrev ffEquiv (X : Scheme.{u}) [IsIntegral X] :
    (rationalFunctionsPresheaf X).obj (op ⊤) ≃+* X.functionField :=
  (rationalFunctionsPresheafTopEquiv X).trans (rationalFunctionsEquivFunctionField X)

private theorem ffEquiv_algebraMap {X : Scheme.{u}} [IsIntegral X] (s : Γ(X, ⊤)) :
    ffEquiv X (algebraMap Γ(X, ⊤) ((rationalFunctionsPresheaf X).obj (op ⊤)) s) =
      X.germToFunctionField ⊤ s := by
  apply (rationalFunctionsEquivFunctionField X).symm.injective
  rw [show (rationalFunctionsEquivFunctionField X).symm (ffEquiv X _) = _ from
    RingEquiv.symm_apply_apply _ _]
  funext Z
  have := Helpers_lem_voc_sections_non_positive.germ_eq_rationalFunctionsEquivFunctionField_symm
    (X := X) ⊤ s (by simp) Z trivial
  exact this.symm

private theorem ffEquiv_scalar_smul {κ : Type u} [Field κ] {X : Scheme.{u}} [IsIntegral X]
    (sX : X ⟶ Spec (.of κ)) (c : κ) (x : (rationalFunctionsPresheaf X).obj (op ⊤)) :
    ffEquiv X (scalarsToGlobalSections κ sX c • x) =
      (letI := MMP.Mori.functionFieldAlgebra sX; algebraMap κ X.functionField c) *
        ffEquiv X x := by
  rw [Algebra.smul_def, map_mul, ffEquiv_algebraMap]
  rfl

/-- The pull-back of a constant along a dominant morphism over `Spec κ` is that constant. -/
private theorem functionFieldMap_algebraMap_of_comp_eq {κ : Type u} [Field κ]
    {X Y : Scheme.{u}} [IsIntegral X] [IsIntegral Y] (sX : X ⟶ Spec (.of κ))
    (sY : Y ⟶ Spec (.of κ)) (p : Y ⟶ X) [IsDominant p] (h : p ≫ sX = sY) (c : κ) :
    functionFieldMap p (letI := MMP.Mori.functionFieldAlgebra sX; algebraMap κ X.functionField c) =
      (letI := MMP.Mori.functionFieldAlgebra sY; algebraMap κ Y.functionField c) := by
  subst h
  letI := MMP.Mori.functionFieldAlgebra sX
  letI := MMP.Mori.functionFieldAlgebra (p ≫ sX)
  letI := MMP.Mori.functionFieldMapAlgebra p
  haveI := MMP.Mori.isScalarTower_functionFieldMap sX p
  exact (IsScalarTower.algebraMap_apply κ X.functionField Y.functionField c).symm

/-- The `κ`-algebra map of function fields induced by a dominant morphism over `Spec κ`. -/
private noncomputable def ffAlgHom {κ : Type u} [Field κ] {X Y : Scheme.{u}} [IsIntegral X]
    [IsIntegral Y] (sX : X ⟶ Spec (.of κ)) (sY : Y ⟶ Spec (.of κ)) (p : Y ⟶ X) [IsDominant p]
    (h : p ≫ sX = sY) :
    letI := MMP.Mori.functionFieldAlgebra sX
    letI := MMP.Mori.functionFieldAlgebra sY
    X.functionField →ₐ[κ] Y.functionField :=
  letI := MMP.Mori.functionFieldAlgebra sX
  letI := MMP.Mori.functionFieldAlgebra sY
  { toRingHom := functionFieldMap p
    commutes' := fun c => functionFieldMap_algebraMap_of_comp_eq sX sY p h c }

private theorem ffAlgHom_apply {κ : Type u} [Field κ] {X Y : Scheme.{u}} [IsIntegral X]
    [IsIntegral Y] (sX : X ⟶ Spec (.of κ)) (sY : Y ⟶ Spec (.of κ)) (p : Y ⟶ X) [IsDominant p]
    (h : p ≫ sX = sY) (x : X.functionField) :
    (ffAlgHom sX sY p h) x = functionFieldMap p x := rfl

/-- The pull-back of rational functions along the identity is the identity. -/
private theorem functionFieldMap_id_apply {X : Scheme.{u}} [IsIntegral X] (x : X.functionField) :
    functionFieldMap (𝟙 X) x = x := by
  have h1 := Helpers_lem_tsr_etale_divisor_lift.functionFieldMap_comp_apply (𝟙 X) (𝟙 X) x
  rw [Helpers_lem_tsr_etale_divisor_lift.functionFieldMap_congr (Category.comp_id (𝟙 X))] at h1
  exact (functionFieldMap (𝟙 X)).injective h1.symm

/-- The projection `p_i` intertwines the automorphism of the fibre power with `e i`. -/
private theorem functionFieldMap_widePullbackAut_π {κ : Type u} [Field κ] {Z : Scheme.{u}}
    [IsIntegral Z] (g : Z ⟶ Spec (.of κ)) (s : ℕ)
    [IsIntegral (widePullback (Spec (.of κ)) (fun _ : Fin s => Z) (fun _ => g))]
    [∀ i, IsDominant (WidePullback.π (fun _ : Fin s => g) i)]
    (e : Fin s → (Z ≅ Z)) (he : ∀ i, (e i).hom ≫ g = g) (i : Fin s) (u : Z.functionField) :
    functionFieldMap (MMP.Flips.widePullbackAut (B := Spec (.of κ))
        (Y := fun _ : Fin s => Z) (fun _ => g) e he).hom
      (functionFieldMap (WidePullback.π (fun _ : Fin s => g) i) u) =
    functionFieldMap (WidePullback.π (fun _ : Fin s => g) i) (functionFieldMap (e i).hom u) := by
  have h : (MMP.Flips.widePullbackAut (B := Spec (.of κ))
        (Y := fun _ : Fin s => Z) (fun _ => g) e he).hom ≫ WidePullback.π (fun _ : Fin s => g) i =
      WidePullback.π (fun _ : Fin s => g) i ≫ (e i).hom := by
    simp [MMP.Flips.widePullbackAut]
  rw [← Helpers_lem_tsr_etale_divisor_lift.functionFieldMap_comp_apply,
    ← Helpers_lem_tsr_etale_divisor_lift.functionFieldMap_comp_apply]
  exact Helpers_lem_tsr_etale_divisor_lift.functionFieldMap_congr h u

/-- Let `κ` be a field, `Z` a proper integral normal locally noetherian `κ`-scheme, `N` a Cartier
divisor on `Z` and `Z^s` the `s`-fold fibre power of `Z` over `κ`, with projections `pᵢ`, assumed
integral and normal. Let a monoid `G` act on `Z` by automorphisms `σ γ` over `κ`, with
`σ 1 = id`, such that pulling back along each `σ γ` preserves `H = H⁰(Z, 𝒪(N))`, and let
`χ₀ : G →* κ`. Then a rational function `F` on `Z^s` lies in `H^{(s)} = H⁰(Z^s, 𝒪(∑ᵢ pᵢ^* N))`
and satisfies `F ∘ σ^{(s)}_γ = (∏ᵢ χ₀ (γ i)) F` for all `γ : Fin s → G`, where
`σ^{(s)}_γ = σ (γ 1) ×_κ ⋯ ×_κ σ (γ s)`, if and only if it lies in the `κ`-span of the products
`∏ᵢ pᵢ^* uᵢ` of rational functions `uᵢ ∈ H` with `uᵢ ∘ σ γ = χ₀ γ • uᵢ` for all `γ ∈ G`. -/
@[mmp "lem_msp_power_rank_one_eigenspaces"]
public theorem mem_eigen_divisorialSubmodule_sum_pullback_iff_mem_span_prod
    {κ : Type u} [Field κ] {Z : Scheme.{u}} [IsIntegral Z] [IsLocallyNoetherian Z] [IsNormal Z]
    (g : Z ⟶ Spec (.of κ)) [IsProper g] (N : Divisor Z) (hN : N.IsCartier) (s : ℕ)
    [IsIntegral (widePullback (Spec (.of κ)) (fun _ : Fin s => Z) (fun _ => g))]
    [IsLocallyNoetherian (widePullback (Spec (.of κ)) (fun _ : Fin s => Z) (fun _ => g))]
    [IsNormal (widePullback (Spec (.of κ)) (fun _ : Fin s => Z) (fun _ => g))]
    [CompactSpace (widePullback (Spec (.of κ)) (fun _ : Fin s => Z) (fun _ => g) : Scheme.{u})]
    [∀ i, IsDominant (WidePullback.π (fun _ : Fin s => g) i)]
    {G : Type*} [Monoid G] (χ₀ : G →* κ) (σ : G → (Z ≅ Z)) (hσg : ∀ γ, (σ γ).hom ≫ g = g)
    (hσ₁ : σ 1 = Iso.refl Z)
    (hσN : ∀ (γ : G) (u : Z.functionField),
      (rationalFunctionsPresheafTopEquiv Z).symm ((rationalFunctionsEquivFunctionField Z).symm u) ∈
          N.divisorialSubmodule ⊤ →
        (rationalFunctionsPresheafTopEquiv Z).symm ((rationalFunctionsEquivFunctionField Z).symm
          (functionFieldMap (σ γ).hom u)) ∈ N.divisorialSubmodule ⊤)
    (F : (widePullback (Spec (.of κ)) (fun _ : Fin s => Z) (fun _ => g) : Scheme.{u}).functionField) :
    letI := MMP.Mori.functionFieldAlgebra g
    letI := MMP.Mori.functionFieldAlgebra (WidePullback.base (fun _ : Fin s => g))
    ((rationalFunctionsPresheafTopEquiv _).symm ((rationalFunctionsEquivFunctionField _).symm F) ∈
        (∑ i, N.pullback (f := WidePullback.π (fun _ : Fin s => g) i) hN
          (fun Zc => MMP.Flips.map_componentGenericPoint_notMem_supp_of_isDominant
            (WidePullback.π (fun _ : Fin s => g) i) N Zc)).divisorialSubmodule ⊤ ∧
      ∀ γ : Fin s → G,
        functionFieldMap (MMP.Flips.widePullbackAut (B := Spec (.of κ))
            (Y := fun _ : Fin s => Z) (fun _ => g) (fun i => σ (γ i)) (fun i => hσg (γ i))).hom F =
          algebraMap κ _ (∏ i, χ₀ (γ i)) * F) ↔
      F ∈ Submodule.span κ
        {x | ∃ u : Fin s → Z.functionField,
          (∀ i, (rationalFunctionsPresheafTopEquiv Z).symm
              ((rationalFunctionsEquivFunctionField Z).symm (u i)) ∈ N.divisorialSubmodule ⊤ ∧
            ∀ γ : G, functionFieldMap (σ γ).hom (u i) = algebraMap κ _ (χ₀ γ) * u i) ∧
          x = ∏ i, functionFieldMap (WidePullback.π (fun _ : Fin s => g) i) (u i)} := by
  classical
  letI instZ : Algebra κ Z.functionField := MMP.Mori.functionFieldAlgebra g
  letI instW : Algebra κ
      (widePullback (Spec (.of κ)) (fun _ : Fin s => Z) (fun _ => g) : Scheme.{u}).functionField :=
    MMP.Mori.functionFieldAlgebra (WidePullback.base (fun _ : Fin s => g))
  letI mH : Module κ (N.divisorialSubmodule ⊤) :=
    Module.compHom _ (scalarsToGlobalSections κ g)
  letI mS : Module κ ((∑ i, N.pullback (f := WidePullback.π (fun _ : Fin s => g) i) hN
        (fun Zc => MMP.Flips.map_componentGenericPoint_notMem_supp_of_isDominant
          (WidePullback.π (fun _ : Fin s => g) i) N Zc)).divisorialSubmodule ⊤) :=
    Module.compHom _ (scalarsToGlobalSections κ (WidePullback.base (fun _ : Fin s => g)))
  obtain ⟨e, he⟩ := exists_linearEquiv_piTensorProduct_divisorialSubmodule_sum_pullback g N hN s
  obtain ⟨hfd, -⟩ := pushforward_divisorialSheaf_isLocallyFreeOfRank_finrank g N hN
  haveI := hfd
  let D := (∑ i, N.pullback (f := WidePullback.π (fun _ : Fin s => g) i) hN
        (fun Zc => MMP.Flips.map_componentGenericPoint_notMem_supp_of_isDominant
          (WidePullback.π (fun _ : Fin s => g) i) N Zc))
  let ιH : N.divisorialSubmodule ⊤ →ₗ[κ] Z.functionField :=
    { toFun := fun x => ffEquiv Z x.1
      map_add' := fun x y => by simp
      map_smul' := fun c x => by
        change ffEquiv Z (scalarsToGlobalSections κ g c • x.1) = _
        rw [ffEquiv_scalar_smul]
        rfl }
  let ev : D.divisorialSubmodule ⊤ →ₗ[κ]
      (widePullback (Spec (.of κ)) (fun _ : Fin s => Z) (fun _ => g) : Scheme.{u}).functionField :=
    { toFun := fun x => ffEquiv _ x.1
      map_add' := fun x y => by simp
      map_smul' := fun c x => by
        change ffEquiv _ (scalarsToGlobalSections κ (WidePullback.base (fun _ : Fin s => g)) c •
          x.1) = _
        rw [ffEquiv_scalar_smul]
        rfl }
  have hι : Function.Injective ιH := fun x y h => Subtype.ext ((ffEquiv Z).injective h)
  have hev : Function.Injective ev := fun x y h => Subtype.ext ((ffEquiv _).injective h)
  let Θ : (⨂[κ] _ : Fin s, N.divisorialSubmodule ⊤) →ₗ[κ]
      (widePullback (Spec (.of κ)) (fun _ : Fin s => Z) (fun _ => g) : Scheme.{u}).functionField :=
    ev ∘ₗ e.toLinearMap
  have hΘ : Function.Injective Θ := hev.comp e.injective
  have hΘt : ∀ u : Fin s → N.divisorialSubmodule ⊤, Θ (⨂ₜ[κ] i, u i) =
      ∏ i, functionFieldMap (WidePullback.π (fun _ : Fin s => g) i) (ιH (u i)) := fun u => he u
  let σ' : G → (Z.functionField →ₗ[κ] Z.functionField) := fun γ =>
    (ffAlgHom g g (σ γ).hom (hσg γ)).toLinearMap
  have hσ' : ∀ γ x, σ' γ x = functionFieldMap (σ γ).hom x := fun _ _ => rfl
  have hmem : ∀ (γ : G) (x : N.divisorialSubmodule ⊤), σ' γ (ιH x) ∈ LinearMap.range ιH := by
    intro γ x
    refine ⟨⟨(ffEquiv Z).symm (functionFieldMap (σ γ).hom (ιH x)), ?_⟩, ?_⟩
    · exact hσN γ _ (by
        have : (rationalFunctionsPresheafTopEquiv Z).symm ((rationalFunctionsEquivFunctionField Z).symm
            (ιH x)) = x.1 := (ffEquiv Z).symm_apply_apply x.1
        rw [this]; exact x.2)
    · exact (ffEquiv Z).apply_symm_apply _
  let act : G → (N.divisorialSubmodule ⊤ →ₗ[κ] N.divisorialSubmodule ⊤) := fun γ =>
    (LinearEquiv.ofInjective ιH hι).symm ∘ₗ
      LinearMap.codRestrict (LinearMap.range ιH) (σ' γ ∘ₗ ιH) (hmem γ)
  have hact : ∀ γ x, ιH (act γ x) = functionFieldMap (σ γ).hom (ιH x) := by
    intro γ x
    have h := congrArg Subtype.val ((LinearEquiv.ofInjective ιH hι).apply_symm_apply
      ⟨σ' γ (ιH x), hmem γ x⟩)
    exact h
  have act_one : act 1 = LinearMap.id := by
    refine LinearMap.ext fun x => ?_
    apply hι
    rw [hact, LinearMap.id_apply,
      Helpers_lem_tsr_etale_divisor_lift.functionFieldMap_congr (a := (σ 1).hom) (b := 𝟙 Z)
        (by rw [hσ₁]; rfl)]
    exact functionFieldMap_id_apply _
  let aut : (Fin s → G) → (widePullback (Spec (.of κ)) (fun _ : Fin s => Z) (fun _ => g) ≅
      widePullback (Spec (.of κ)) (fun _ : Fin s => Z) (fun _ => g)) := fun γ =>
    MMP.Flips.widePullbackAut (B := Spec (.of κ)) (Y := fun _ : Fin s => Z) (fun _ => g)
      (fun i => σ (γ i)) (fun i => hσg (γ i))
  have haut : ∀ γ, (aut γ).hom ≫ WidePullback.base (fun _ : Fin s => g) =
      WidePullback.base (fun _ : Fin s => g) := fun γ => by
    simp [aut, MMP.Flips.widePullbackAut]
  let A : (Fin s → G) → (widePullback (Spec (.of κ)) (fun _ : Fin s => Z) (fun _ => g) :
      Scheme.{u}).functionField →ₗ[κ]
      (widePullback (Spec (.of κ)) (fun _ : Fin s => Z) (fun _ => g) : Scheme.{u}).functionField :=
    fun γ => (ffAlgHom (WidePullback.base (fun _ : Fin s => g))
      (WidePullback.base (fun _ : Fin s => g)) (aut γ).hom (haut γ)).toLinearMap
  have hAapp : ∀ γ x, A γ x = functionFieldMap (aut γ).hom x := fun _ _ => rfl
  have hA : ∀ (γ : Fin s → G) t, Θ (PiTensorProduct.map (fun i => act (γ i)) t) = A γ (Θ t) := by
    intro γ t
    induction t using PiTensorProduct.induction_on with
    | smul_tprod r u =>
      simp only [map_smul, PiTensorProduct.map_tprod]
      congr 1
      rw [hΘt, hΘt, hAapp, map_prod]
      refine Finset.prod_congr rfl fun i _ => ?_
      rw [hact]
      exact (functionFieldMap_widePullbackAut_π g s (fun i => σ (γ i)) (fun i => hσg (γ i)) i _).symm
    | add x y hx hy => simp only [map_add, hx, hy]
  have hR1 : ∀ s' : ⨂[κ] _ : Fin s, eigenSpace χ₀ act,
      Θ (PiTensorProduct.map (fun _ : Fin s => (eigenSpace χ₀ act).subtype) s') ∈
      Submodule.span κ
        {x | ∃ u : Fin s → Z.functionField,
          (∀ i, (rationalFunctionsPresheafTopEquiv Z).symm
              ((rationalFunctionsEquivFunctionField Z).symm (u i)) ∈ N.divisorialSubmodule ⊤ ∧
            ∀ γ : G, functionFieldMap (σ γ).hom (u i) = algebraMap κ _ (χ₀ γ) * u i) ∧
          x = ∏ i, functionFieldMap (WidePullback.π (fun _ : Fin s => g) i) (u i)} := by
    intro s'
    induction s' using PiTensorProduct.induction_on with
    | smul_tprod r w =>
      simp only [map_smul, PiTensorProduct.map_tprod]
      refine Submodule.smul_mem _ r ?_
      rw [hΘt]
      refine Submodule.subset_span ⟨fun i => ιH ((w i : eigenSpace χ₀ act) : N.divisorialSubmodule ⊤),
        ⟨fun i => ⟨?_, fun γ => ?_⟩, rfl⟩⟩
      · have : (rationalFunctionsPresheafTopEquiv Z).symm ((rationalFunctionsEquivFunctionField Z).symm
            (ιH ((w i : eigenSpace χ₀ act) : N.divisorialSubmodule ⊤))) =
            ((w i : eigenSpace χ₀ act) : N.divisorialSubmodule ⊤).1 :=
          (ffEquiv Z).symm_apply_apply _
        rw [this]
        exact ((w i : eigenSpace χ₀ act) : N.divisorialSubmodule ⊤).2
      · rw [← hact, (mem_eigenSpace _ _ _).mp (w i).2 γ, map_smul, Algebra.smul_def]
    | add x y hx hy =>
      rw [map_add, map_add]
      exact Submodule.add_mem _ hx hy
  have key := eigen_iff_mem_image (ι := Fin s) χ₀ act act_one Θ hΘ A hA F
  have hL : ((rationalFunctionsPresheafTopEquiv _).symm ((rationalFunctionsEquivFunctionField _).symm F) ∈
      D.divisorialSubmodule ⊤) ↔ F ∈ LinearMap.range Θ := by
    constructor
    · intro h
      obtain ⟨t, ht⟩ := e.surjective ⟨_, h⟩
      refine ⟨t, ?_⟩
      show ffEquiv _ (e t).1 = F
      rw [ht]
      exact (ffEquiv _).apply_symm_apply F
    · rintro ⟨t, rfl⟩
      have h2 : (rationalFunctionsPresheafTopEquiv _).symm ((rationalFunctionsEquivFunctionField _).symm
          (Θ t)) = (e t).1 := (ffEquiv _).symm_apply_apply _
      rw [h2]
      exact (e t).2
  have hsc : ∀ γ : Fin s → G, (functionFieldMap (aut γ).hom F =
      algebraMap κ _ (∏ i, χ₀ (γ i)) * F) ↔ (A γ F = (∏ i, χ₀ (γ i)) • F) := fun γ => by
    rw [Algebra.smul_def]; rfl
  have hR : (∃ t ∈ LinearMap.range (PiTensorProduct.map
        (fun _ : Fin s => (eigenSpace χ₀ act).subtype)), Θ t = F) ↔
      F ∈ Submodule.span κ
        {x | ∃ u : Fin s → Z.functionField,
          (∀ i, (rationalFunctionsPresheafTopEquiv Z).symm
              ((rationalFunctionsEquivFunctionField Z).symm (u i)) ∈ N.divisorialSubmodule ⊤ ∧
            ∀ γ : G, functionFieldMap (σ γ).hom (u i) = algebraMap κ _ (χ₀ γ) * u i) ∧
          x = ∏ i, functionFieldMap (WidePullback.π (fun _ : Fin s => g) i) (u i)} := by
    constructor
    · rintro ⟨_, ⟨s', rfl⟩, rfl⟩
      exact hR1 s'
    · intro h
      have hle : Submodule.span κ
          {x | ∃ u : Fin s → Z.functionField,
          (∀ i, (rationalFunctionsPresheafTopEquiv Z).symm
              ((rationalFunctionsEquivFunctionField Z).symm (u i)) ∈ N.divisorialSubmodule ⊤ ∧
            ∀ γ : G, functionFieldMap (σ γ).hom (u i) = algebraMap κ _ (χ₀ γ) * u i) ∧
          x = ∏ i, functionFieldMap (WidePullback.π (fun _ : Fin s => g) i) (u i)} ≤
          Submodule.map Θ (LinearMap.range (PiTensorProduct.map
            (fun _ : Fin s => (eigenSpace χ₀ act).subtype))) := by
        refine Submodule.span_le.mpr ?_
        rintro x ⟨u, hu, rfl⟩
        have hmemu : ∀ i, (ffEquiv Z).symm (u i) ∈ N.divisorialSubmodule ⊤ := fun i => (hu i).1
        let v : Fin s → N.divisorialSubmodule ⊤ := fun i => ⟨(ffEquiv Z).symm (u i), hmemu i⟩
        have hιv : ∀ i, ιH (v i) = u i := fun i => (ffEquiv Z).apply_symm_apply _
        have hveig : ∀ i, v i ∈ eigenSpace χ₀ act := by
          intro i
          rw [mem_eigenSpace]
          intro γ
          apply hι
          rw [hact, map_smul, hιv, (hu i).2 γ, Algebra.smul_def]
        refine Submodule.mem_map.mpr ⟨_, ⟨⨂ₜ[κ] i, (⟨v i, hveig i⟩ : eigenSpace χ₀ act), rfl⟩, ?_⟩
        rw [PiTensorProduct.map_tprod, hΘt]
        refine Finset.prod_congr rfl fun i _ => ?_
        rw [Submodule.subtype_apply, hιv]
      obtain ⟨t, ht, hF⟩ := Submodule.mem_map.mp (hle h)
      exact ⟨t, ht, hF⟩
  exact (and_congr hL (forall_congr' hsc)).trans (key.trans hR)

end MMP.Mori.Divisor

end
