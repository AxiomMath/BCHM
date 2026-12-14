module
public import MMP.AlgebraicGeometry.Divisor.DivisorialPullback

/-!
# The divisorial sheaf of a pulled-back sum on a fibre power

Let `κ` be a field, `Z` a proper integral normal locally noetherian `κ`-scheme, `N` a Cartier
divisor on `Z` and `W = Z ×_κ ⋯ ×_κ Z` (`s` factors), with projections `p_i : W ⟶ Z`, which we
assume integral and normal, with dominant projections. Then `𝒪_Z(N)` is a line bundle, and
`p_1^* 𝒪_Z(N) ⊗ ⋯ ⊗ p_s^* 𝒪_Z(N) ≅ 𝒪_W(∑ᵢ pᵢ^* N)` as `𝒪_W`-modules. On global sections this
gives a `κ`-linear isomorphism `Γ(W, ⨂ᵢ pᵢ^* 𝒪_Z(N)) ≃ H⁰(W, 𝒪_W(∑ᵢ pᵢ^* N))`.

## Main results

* `isLineBundle_divisorialSheaf_and_exists_tensor_pullback_iso_sum_pullback`:
  `𝒪_Z(N)` is a line bundle, and `⨂ᵢ pᵢ^* 𝒪_Z(N) ≅ 𝒪_W(∑ᵢ pᵢ^* N)` together with the induced
  `κ`-linear isomorphism on global sections.

## Implementation notes

* The fibre power `W` is the wide pullback of `s` copies of `g : Z ⟶ Spec κ`, with
  projections `p_i = Limits.WidePullback.π` and structure morphism `Limits.WidePullback.base`.
* The `s`-fold tensor product is the right fold `M₁ ⊗ (M₂ ⊗ ⋯ ⊗ (Mₛ ⊗ 𝒪_W))` of the list of
  factors, matching `nonempty_pushforward_tensor_pullback_widePullback_iso`; for `s = 0` it is
  `𝒪_W`, and the isomorphism holds for every `s`.
* "Invertible" is `Intersection.Scheme.Modules.IsLineBundle` (locally free of rank one), the
  hypothesis of the Künneth formula `nonempty_pushforward_tensor_pullback_widePullback_iso`.
* In [Ambro2004] the isomorphism is multiplication of rational functions,
  `⊗ᵢ pᵢ^* uᵢ ↦ ∏ᵢ pᵢ^* uᵢ`. The main result asserts only that an isomorphism `φ` of
  `𝒪_W`-modules exists, together with the `κ`-linear isomorphism it induces on global sections
  (`κ` acting through `Mori.scalarsToGlobalSections` of the structure morphism).

## References

* [F. Ambro, *Shokurov's boundary property*][Ambro2004], §2
-/

@[expose] public section

universe u

open CategoryTheory CategoryTheory.Limits CategoryTheory.MonoidalCategory AlgebraicGeometry
  Opposite

namespace MMP.Mori.Divisor

section Helpers

variable {X : Scheme.{u}} [IsLocallyNoetherian X] [IsNormal X]

/-- A finite sum of Cartier divisors is Cartier. -/
private theorem isCartier_sum_aux {s : ℕ} (D : Fin s → Divisor X) (hD : ∀ i, (D i).IsCartier) :
    (∑ i, D i).IsCartier := by
  induction s with
  | zero => simpa using isCartier_zero (X := X)
  | succ s ih =>
    rw [Fin.sum_univ_succ]
    exact (hD 0).add (ih (fun i => D i.succ) (fun i => hD i.succ))

/-- The divisorial sheaf of a Cartier divisor is a line bundle. -/
private theorem isLineBundle_aux [CompactSpace X] {D : Divisor X} (hD : D.IsCartier) :
    Intersection.Scheme.Modules.IsLineBundle D.divisorialSheaf := by
  intro x
  obtain ⟨U, hxU, ψ, hψ⟩ := hD x
  exact ⟨U, hxU, ⟨hψ.restrictDivisorialSheafIso ≪≫
    (Limits.coproductUniqueIso (fun _ : ULift.{u} (Fin 1) =>
      SheafOfModules.unit (U : Scheme.{u}).ringCatSheaf)).symm⟩⟩

/-- A right-nested tensor product of line bundles isomorphic to divisorial sheaves of Cartier
divisors is the divisorial sheaf of the sum. -/
private noncomputable def foldIso [CompactSpace X] :
    ∀ {s : ℕ} (M : Fin s → X.Modules) (D : Fin s → Divisor X) (_ : ∀ i, (D i).IsCartier)
      (_ : ∀ i, M i ≅ (D i).divisorialSheaf),
      (List.ofFn M).foldr (· ⊗ ·) (𝟙_ X.Modules) ≅ (∑ i, D i).divisorialSheaf
  | 0, M, D, _, _ =>
    eqToIso (by simp only [List.ofFn_zero, List.foldr_nil]; rfl) ≪≫
      (divisorialSheafZeroIso (X := X)).symm ≪≫
      eqToIso (by simp)
  | s + 1, M, D, hD, e =>
    eqToIso (by simp [List.ofFn_succ]) ≪≫
      tensorIso (e 0) (foldIso (fun i => M i.succ) (fun i => D i.succ) (fun i => hD i.succ)
        (fun i => e i.succ)) ≪≫
      (hD 0).divisorialSheafTensorIso (isCartier_sum_aux _ (fun i => hD i.succ)) ≪≫
      eqToIso (by rw [Fin.sum_univ_succ])

/-- An isomorphism of `𝒪_W`-modules induces a `κ`-linear isomorphism on global sections, for any
ring map `ρ : κ →+* Γ(W, ⊤)`. -/
private noncomputable def linEquivOfIso {κ : Type u} [Field κ] {W : Scheme.{u}}
    (ρ : κ →+* Γ(W, ⊤)) {F G : W.Modules} (φ : F ≅ G) :
    letI : Module κ Γ(F, ⊤) := Module.compHom _ ρ
    letI : Module κ Γ(G, ⊤) := Module.compHom _ ρ
    Γ(F, ⊤) ≃ₗ[κ] Γ(G, ⊤) :=
  letI : Module κ Γ(F, ⊤) := Module.compHom _ ρ
  letI : Module κ Γ(G, ⊤) := Module.compHom _ ρ
  { toFun := fun x => φ.hom.val.app (op ⊤) x
    map_add' := fun x y => map_add _ x y
    map_smul' := fun c x => (φ.hom.val.app (op ⊤)).hom.map_smul (ρ c) x
    invFun := fun y => φ.inv.val.app (op ⊤) y
    left_inv := fun x =>
      congr_arg (fun f : F ⟶ F => (f.val.app (op ⊤)).hom x) φ.hom_inv_id
    right_inv := fun x =>
      congr_arg (fun f : G ⟶ G => (f.val.app (op ⊤)).hom x) φ.inv_hom_id }

end Helpers

/-- **The divisorial sheaf of a pulled-back sum on a fibre power.** Let `g : Z ⟶ Spec κ` be
proper, with `Z` integral, normal and locally noetherian, `N` a Cartier divisor on `Z`, and let
the `s`-th fibre power `W` (projections `p_i`, dominant) be integral and normal. Then `𝒪_Z(N)` is
a line bundle, there is an isomorphism of `𝒪_W`-modules
`φ : p_1^* 𝒪_Z(N) ⊗ ⋯ ⊗ p_s^* 𝒪_Z(N) ≅ 𝒪_W(∑ᵢ pᵢ^* N)`, and `φ` induces on global sections a
`κ`-linear isomorphism `Γ(W, ⨂ᵢ pᵢ^* 𝒪_Z(N)) ≃ H⁰(W, 𝒪_W(∑ᵢ pᵢ^* N))`. -/
@[mmp "lem_msp_power_rank_one_product_sheaf_iso"]
public theorem isLineBundle_divisorialSheaf_and_exists_tensor_pullback_iso_sum_pullback
    {κ : Type u} [Field κ] {Z : Scheme.{u}} [IsIntegral Z] [IsLocallyNoetherian Z] [IsNormal Z]
    (g : Z ⟶ Spec (.of κ)) [IsProper g] (N : Divisor Z) (hN : N.IsCartier) (s : ℕ)
    [IsIntegral (widePullback (Spec (.of κ)) (fun _ : Fin s => Z) (fun _ => g))]
    [IsLocallyNoetherian (widePullback (Spec (.of κ)) (fun _ : Fin s => Z) (fun _ => g))]
    [IsNormal (widePullback (Spec (.of κ)) (fun _ : Fin s => Z) (fun _ => g))]
    [CompactSpace (widePullback (Spec (.of κ)) (fun _ : Fin s => Z) (fun _ => g) : Scheme.{u})]
    [∀ i, IsDominant (WidePullback.π (fun _ : Fin s => g) i)] :
    Intersection.Scheme.Modules.IsLineBundle N.divisorialSheaf ∧
      ∃ φ : (List.ofFn fun i ↦ (Scheme.Modules.pullback
            (WidePullback.π (fun _ : Fin s => g) i)).obj N.divisorialSheaf).foldr
              (· ⊗ ·) (𝟙_ _) ≅
          (∑ i, N.pullback (f := WidePullback.π (fun _ : Fin s => g) i) hN
            (fun Zc => MMP.Flips.map_componentGenericPoint_notMem_supp_of_isDominant
              (WidePullback.π (fun _ : Fin s => g) i) N Zc)).divisorialSheaf,
        letI : Module κ Γ((List.ofFn fun i ↦ (Scheme.Modules.pullback
            (WidePullback.π (fun _ : Fin s => g) i)).obj N.divisorialSheaf).foldr
              (· ⊗ ·) (𝟙_ _), ⊤) :=
          Module.compHom _ (scalarsToGlobalSections κ (WidePullback.base (fun _ : Fin s => g)))
        letI : Module κ ((∑ i, N.pullback (f := WidePullback.π (fun _ : Fin s => g) i) hN
            (fun Zc => MMP.Flips.map_componentGenericPoint_notMem_supp_of_isDominant
              (WidePullback.π (fun _ : Fin s => g) i) N Zc)).divisorialSubmodule ⊤) :=
          Module.compHom _ (scalarsToGlobalSections κ (WidePullback.base (fun _ : Fin s => g)))
        ∃ e : Γ((List.ofFn fun i ↦ (Scheme.Modules.pullback
            (WidePullback.π (fun _ : Fin s => g) i)).obj N.divisorialSheaf).foldr
              (· ⊗ ·) (𝟙_ _), ⊤) ≃ₗ[κ]
            (∑ i, N.pullback (f := WidePullback.π (fun _ : Fin s => g) i) hN
              (fun Zc => MMP.Flips.map_componentGenericPoint_notMem_supp_of_isDominant
                (WidePullback.π (fun _ : Fin s => g) i) N Zc)).divisorialSubmodule ⊤,
          ∀ x, (e x : Γ((∑ i, N.pullback (f := WidePullback.π (fun _ : Fin s => g) i) hN
              (fun Zc => MMP.Flips.map_componentGenericPoint_notMem_supp_of_isDominant
                (WidePullback.π (fun _ : Fin s => g) i) N Zc)).divisorialSheaf, ⊤)) =
            φ.hom.val.app (op ⊤) x := by
  haveI : CompactSpace Z := QuasiCompact.compactSpace_of_compactSpace g
  have hB : ∀ i, ∀ Zc, (WidePullback.π (fun _ : Fin s => g) i)
      (MMP.Mori.componentGenericPoint _ Zc) ∉ N.supp := fun i Zc =>
    MMP.Flips.map_componentGenericPoint_notMem_supp_of_isDominant
      (WidePullback.π (fun _ : Fin s => g) i) N Zc
  have hDc : ∀ i, (N.pullback (f := WidePullback.π (fun _ : Fin s => g) i) hN (hB i)).IsCartier :=
    fun i => hN.isCartier_pullback (WidePullback.π (fun _ : Fin s => g) i) (hB i)
  let e : ∀ i, (Scheme.Modules.pullback
        (WidePullback.π (fun _ : Fin s => g) i)).obj N.divisorialSheaf ≅
      (N.pullback (f := WidePullback.π (fun _ : Fin s => g) i) hN (hB i)).divisorialSheaf :=
    fun i => (nonempty_divisorialSheaf_pullback_iso hN
      (WidePullback.π (fun _ : Fin s => g) i) (hB i)).some.symm
  refine ⟨isLineBundle_aux hN, foldIso _ _ hDc e, ?_⟩
  exact ⟨linEquivOfIso (scalarsToGlobalSections κ (WidePullback.base (fun _ : Fin s => g)))
    (foldIso _ _ hDc e), fun x => rfl⟩

end MMP.Mori.Divisor
