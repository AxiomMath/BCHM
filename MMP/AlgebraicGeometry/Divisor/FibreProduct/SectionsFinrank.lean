module
public import Mathlib
public import MMP.Attr
public import MMP.AlgebraicGeometry.Divisor.FibreProduct.SectionsProduct
public import MMP.AlgebraicGeometry.Divisor.FibreProduct.PushforwardLocallyFree
public import MMP.AlgebraicGeometry.Divisor.FibreProduct.DivisorialSheafPullbackSum
public import MMP.AlgebraicGeometry.Cohomology.RelativeKunnethDegreeZero

/-!
# The dimension of the sections on a fibre power

Let `κ` be a field, `Z` a proper integral normal locally noetherian `κ`-scheme, `N` a Cartier
divisor on `Z`, and `W = Z ×_κ ⋯ ×_κ Z` the `s`-fold fibre power, an integral normal scheme
whose projections `p_i : W ⟶ Z` are dominant. Let `H = H⁰(Z, 𝒪_Z(N))` and
`H^{(s)} = H⁰(W, 𝒪_W(∑ᵢ pᵢ^* N))`. Then `H^{(s)}` is a finite-dimensional `κ`-vector space and
`dim_κ H^{(s)} = (dim_κ H)^s`.

Write `g : Z ⟶ Spec κ` and `w : W ⟶ Spec κ` for the structure morphisms. The relative Künneth
formula over `Spec κ` gives `w_* (⨂ᵢ pᵢ^* 𝒪_Z(N)) ≅ ⨂ᵢ g_* 𝒪_Z(N)`, whose global sections are
the `s`-fold tensor power `H^{⊗ s}`, and `⨂ᵢ pᵢ^* 𝒪_Z(N) ≅ 𝒪_W(∑ᵢ pᵢ^* N)`.

## Main results

* `Mori.Divisor.finiteDimensional_and_finrank_divisorialSubmodule_sum_pullback_eq_pow`:
  `H^{(s)}` is finite-dimensional over `κ` and `dim_κ H^{(s)} = (dim_κ H)^s`.

## Implementation notes

* The fibre power `W` is the wide pullback of `s` copies of `g : Z ⟶ Spec κ`, with
  projections `p_i = Limits.WidePullback.π` and structure morphism `Limits.WidePullback.base`.
* `H` and `H^{(s)}` are `Mori.Divisor.divisorialSubmodule` over the top open, on which `κ` acts
  through `Mori.scalarsToGlobalSections` of `g`, resp. of the structure morphism.
* The statement holds for every `s`; for `s = 0`, `W = Spec κ` and `H^{(0)} = κ`.

## References

* F. Ambro, *Shokurov's boundary property*, J. Differential Geom. 67 (2004), §2
-/

@[expose] public section

universe u

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry Opposite

namespace MMP.Mori.Divisor

open MonoidalCategory in
/-- The right-nested tensor product of sheaves on `Spec κ` isomorphic to the sheaves `M i~`
associated to finite-dimensional `κ`-vector spaces is the sheaf associated to a
finite-dimensional space whose dimension is the product of the dimensions. -/
private theorem exists_tilde_fold {κ : Type u} [Field κ] :
    ∀ (s : ℕ) (G : Fin s → (Spec (CommRingCat.of κ)).Modules) (M : Fin s → ModuleCat.{u} κ)
      (_ : ∀ i, FiniteDimensional κ (M i)) (_ : ∀ i, G i ≅ tilde (M i)),
      ∃ P : ModuleCat.{u} κ, FiniteDimensional κ P ∧
        Module.finrank κ P = ∏ i, Module.finrank κ (M i) ∧
        Nonempty ((List.ofFn G).foldr (· ⊗ ·) (𝟙_ _) ≅ tilde P)
  | 0, G, M, _, _ => by
    refine ⟨ModuleCat.of κ κ, inferInstanceAs (FiniteDimensional κ κ), by simp, ⟨?_⟩⟩
    exact eqToIso (by simp) ≪≫ (Iso.refl _ : 𝟙_ (Spec (CommRingCat.of κ)).Modules ≅
      SheafOfModules.unit (Spec (CommRingCat.of κ)).ringCatSheaf) ≪≫
      (tildeSelf (R := CommRingCat.of κ)).symm
  | s + 1, G, M, hM, e => by
    obtain ⟨P, hP, hP1, ⟨eP⟩⟩ := exists_tilde_fold s (fun i => G i.succ) (fun i => M i.succ)
      (fun i => hM i.succ) (fun i => e i.succ)
    haveI := hM 0
    haveI := hP
    haveI : Module.Free κ (M 0) := Module.Free.of_divisionRing κ _
    haveI : Module.Free κ P := Module.Free.of_divisionRing κ _
    refine ⟨M 0 ⊗ P, ?_, ?_, ⟨?_⟩⟩
    · exact inferInstanceAs (FiniteDimensional κ (TensorProduct κ (M 0) P))
    · rw [Fin.prod_univ_succ, ← hP1]
      exact Module.finrank_tensorProduct
    · have h : (List.ofFn G).foldr (· ⊗ ·) (𝟙_ (Spec (CommRingCat.of κ)).Modules) =
          G 0 ⊗ (List.ofFn fun i : Fin s => G i.succ).foldr (· ⊗ ·) (𝟙_ _) := by
        rw [List.ofFn_succ]; rfl
      exact eqToIso h ≪≫ tensorIso (e 0) eP ≪≫ tensorSheafTildeIso (CommRingCat.of κ) (M 0) P

/-- The global sections of a module, as a `κ`-vector space through the structure morphism, are
the `κ`-linear image of the sections of its pushforward to `Spec κ`. -/
private noncomputable def sectionsLinearEquivPushforward {κ : Type u} [Field κ] {W : Scheme.{u}}
    (w : W ⟶ Spec (.of κ)) (F : W.Modules) :
    letI : Module κ Γ(F, ⊤) := Module.compHom _ (scalarsToGlobalSections κ w)
    Γ(F, ⊤) ≃ₗ[κ] ((modulesSpecToSheaf.obj
      ((Scheme.Modules.pushforward w).obj F)).presheaf.obj (op ⊤) : ModuleCat.{u} κ) :=
  letI : Module κ Γ(F, ⊤) := Module.compHom _ (scalarsToGlobalSections κ w)
  { toFun := fun x => x
    map_add' := fun _ _ => rfl
    map_smul' := fun _ _ => rfl
    invFun := fun x => x
    left_inv := fun _ => rfl
    right_inv := fun _ => rfl }

/-- If the pushforward of `F` to `Spec κ` is the sheaf associated to `P`, the sections of `F`
are `κ`-linearly equivalent to `P`. -/
private noncomputable def sectionsLinearEquivOfIsoTilde {κ : Type u} [Field κ] {W : Scheme.{u}}
    (w : W ⟶ Spec (.of κ)) (F : W.Modules) (P : ModuleCat.{u} κ)
    (T : (Scheme.Modules.pushforward w).obj F ≅ tilde (R := CommRingCat.of κ) P) :
    letI : Module κ Γ(F, ⊤) := Module.compHom _ (scalarsToGlobalSections κ w)
    Γ(F, ⊤) ≃ₗ[κ] P :=
  letI : Module κ Γ(F, ⊤) := Module.compHom _ (scalarsToGlobalSections κ w)
  let I1 := modulesSpecToSheaf.mapIso T
  let I2 := (TopCat.Sheaf.forget _ _).mapIso I1
  let I3 := I2.app (op ⊤)
  let I4 := I3 ≪≫ (tilde.isoTop (R := CommRingCat.of κ) P).symm
  (sectionsLinearEquivPushforward w F).trans (Iso.toLinearEquiv I4)

/-- **The dimension of the sections on a fibre power.** Let `g : Z ⟶ Spec κ` be proper, with `Z`
integral, normal and locally noetherian, `N` a Cartier divisor on `Z`, and let the `s`-th fibre
power `W` (projections `p_i`, dominant) be integral and normal. Then
`H⁰(W, 𝒪_W(∑ᵢ pᵢ^* N))` is finite-dimensional over `κ`, of dimension `(dim_κ H⁰(Z, 𝒪_Z(N)))^s`. -/
@[mmp "lem_msp_power_rank_one_product_dimension"]
public theorem finiteDimensional_and_finrank_divisorialSubmodule_sum_pullback_eq_pow
    {κ : Type u} [Field κ] {Z : Scheme.{u}} [IsIntegral Z] [IsLocallyNoetherian Z] [IsNormal Z]
    (g : Z ⟶ Spec (.of κ)) [IsProper g] (N : Divisor Z) (hN : N.IsCartier) (s : ℕ)
    [IsIntegral (widePullback (Spec (.of κ)) (fun _ : Fin s => Z) (fun _ => g))]
    [IsLocallyNoetherian (widePullback (Spec (.of κ)) (fun _ : Fin s => Z) (fun _ => g))]
    [IsNormal (widePullback (Spec (.of κ)) (fun _ : Fin s => Z) (fun _ => g))]
    [CompactSpace (widePullback (Spec (.of κ)) (fun _ : Fin s => Z) (fun _ => g) : Scheme.{u})]
    [∀ i, IsDominant (WidePullback.π (fun _ : Fin s => g) i)] :
    letI : Module κ (N.divisorialSubmodule ⊤) :=
      Module.compHom _ (scalarsToGlobalSections κ g)
    letI : Module κ ((∑ i, N.pullback (f := WidePullback.π (fun _ : Fin s => g) i) hN
        (fun Zc => MMP.Flips.map_componentGenericPoint_notMem_supp_of_isDominant
          (WidePullback.π (fun _ : Fin s => g) i) N Zc)).divisorialSubmodule ⊤) :=
      Module.compHom _ (scalarsToGlobalSections κ (WidePullback.base (fun _ : Fin s => g)))
    FiniteDimensional κ ((∑ i, N.pullback (f := WidePullback.π (fun _ : Fin s => g) i) hN
        (fun Zc => MMP.Flips.map_componentGenericPoint_notMem_supp_of_isDominant
          (WidePullback.π (fun _ : Fin s => g) i) N Zc)).divisorialSubmodule ⊤) ∧
      Module.finrank κ ((∑ i, N.pullback (f := WidePullback.π (fun _ : Fin s => g) i) hN
          (fun Zc => MMP.Flips.map_componentGenericPoint_notMem_supp_of_isDominant
            (WidePullback.π (fun _ : Fin s => g) i) N Zc)).divisorialSubmodule ⊤) =
        Module.finrank κ (N.divisorialSubmodule ⊤) ^ s := by
  letI : Module κ (N.divisorialSubmodule ⊤) :=
    Module.compHom _ (scalarsToGlobalSections κ g)
  letI : Module κ ((∑ i, N.pullback (f := WidePullback.π (fun _ : Fin s => g) i) hN
        (fun Zc => MMP.Flips.map_componentGenericPoint_notMem_supp_of_isDominant
          (WidePullback.π (fun _ : Fin s => g) i) N Zc)).divisorialSubmodule ⊤) :=
    Module.compHom _ (scalarsToGlobalSections κ (WidePullback.base (fun _ : Fin s => g)))
  haveI : CompactSpace Z := QuasiCompact.compactSpace_of_compactSpace g
  obtain ⟨hfd, ⟨e1⟩, -, hloc⟩ := pushforward_divisorialSheaf_isLocallyFreeOfRank_finrank g N hN
  obtain ⟨hlb, φ, e, he⟩ :=
    isLineBundle_divisorialSheaf_and_exists_tensor_pullback_iso_sum_pullback g N hN s
  obtain ⟨K⟩ := MMP.nonempty_pushforward_tensor_pullback_widePullback_iso
    (fun _ : Fin s => g) (fun _ => N.divisorialSheaf) (fun _ => hlb) (fun _ => hloc)
  obtain ⟨P, hP, hP1, ⟨eP⟩⟩ := exists_tilde_fold s
    (fun _ : Fin s => (Scheme.Modules.pushforward g).obj N.divisorialSheaf)
    (fun _ => ModuleCat.of κ (N.divisorialSubmodule ⊤)) (fun _ => hfd) (fun _ => e1)
  let L := sectionsLinearEquivOfIsoTilde (WidePullback.base (fun _ : Fin s => g)) _ P (K ≪≫ eP)
  let L' := L.symm.trans e
  refine ⟨LinearEquiv.finiteDimensional L', ?_⟩
  rw [← L'.finrank_eq, hP1]
  simp

end MMP.Mori.Divisor
