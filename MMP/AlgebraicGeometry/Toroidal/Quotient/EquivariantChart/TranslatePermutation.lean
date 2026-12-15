module
public import MMP.AlgebraicGeometry.Toroidal.Quotient.EquivariantChart.ActionFromAutomorphisms
public import MMP.AlgebraicGeometry.Toroidal.Quotient.EquivariantChart.EquivarianceOnPoints
public import MMP.AlgebraicGeometry.Toroidal.Quotient.EquivariantChart.PointAction

/-!
# The permutation action on a fibre product of translates

Let `k` be an algebraically closed field of characteristic zero and `N` a finite abelian group,
and let the diagonalizable group `H = Spec k[N]` act on a `k`-scheme `S`. For a `k`-point `h` of
`H` let `σ_h : S ⟶ S` be the composite of `S ≅ {h} × S ↪ H × S` with the action. For a
morphism `φ : U ⟶ S` of `k`-schemes let `S̃₀` be the wide fibre product over `S` of the morphisms
`φ ≫ σ_h : U ⟶ S`, indexed by the `k`-points `h` of `H`, with projections `pr_h : S̃₀ ⟶ U`. Then
`H` acts on `S̃₀` by permuting the factors: there is an action of `H` on `S̃₀` such that, for all
`k`-points `g` and `h` of `H`, the automorphism `σ̃_g` of `S̃₀` given by `g` satisfies
`σ̃_g ≫ pr_h = pr_{g⁻¹ h}`, and for this action `pr_1 ≫ φ : S̃₀ ⟶ S` is `H`-equivariant, where
`pr_1` is the projection indexed by the identity point `1` of `H`.

## Main results

* `exists_modObj_widePullback_smul_comp_π`: the permutation action of `H` on the wide fibre product
  of the translates `φ ≫ σ_h`, for which `pr_1 ≫ φ` is equivariant.

## Implementation notes

* The group `H` is the diagonalizable group scheme `Spec k[N]` of a finite abelian group `N`, its
  character group, as a group object of `Over (Spec k)`; an action is a `CategoryTheory.ModObj`
  structure and equivariance is `CategoryTheory.IsModHom`. The points of `H` are the morphisms
  `𝟙_ ⟶ H` in `Over (Spec k)`, with the group structure `CategoryTheory.Hom.group`; the
  automorphism of `S` given by a point `h` is `lift (toUnit S ≫ h) (𝟙 S) ≫ ModObj.smul`.
* The fibre product is `CategoryTheory.Limits.widePullback` in `Over (Spec k)`, whose underlying
  scheme is the wide fibre product over `S`. Its existence is taken as an instance argument; it
  holds because the index type of points of `H` is finite.
* [AbramovichKaru2000] states this result over `ℂ`; here `k` is any algebraically closed field
  of characteristic zero.

## References

* [D. Abramovich, K. Karu, *Weak semistable reduction in characteristic 0*][AbramovichKaru2000]
-/

open CategoryTheory CategoryTheory.Limits MonoidalCategory CartesianMonoidalCategory
  AlgebraicGeometry
open scoped MonObj

universe u

namespace MMP

/-- **The permutation action on a fibre product of translates.** Let `H = Spec k[N]` act on the
`k`-scheme `S`, let `φ : U ⟶ S` be a morphism over `k`, and let `S̃₀` be the wide fibre product
over `S` of the translates `φ ≫ σ_h` for the points `h` of `H`, where
`σ_h = lift (toUnit S ≫ h) (𝟙 S) ≫ ModObj.smul`. Then `S̃₀` carries an `H`-action whose point
automorphisms `σ̃_g` satisfy `σ̃_g ≫ pr_h = pr_{g⁻¹ h}` for all points `g, h`, and for which
`pr_1 ≫ φ` is `H`-equivariant. -/
@[mmp "lem_tzn1_qt_equivariant_neighbourhood_permutation"]
public theorem exists_modObj_widePullback_smul_comp_π {k : Type u} [Field k] [IsAlgClosed k]
    [CharZero k] {N : Type u} [AddCommGroup N] [Finite N] {S U : Over (Spec (.of k))}
    [ModObj ((Spec (.of (AddMonoidAlgebra k N))).asOver (Spec (.of k))) S] (φ : U ⟶ S)
    [HasWidePullback S
      (fun _ : 𝟙_ (Over (Spec (.of k))) ⟶ (Spec (.of (AddMonoidAlgebra k N))).asOver
        (Spec (.of k)) ↦ U)
      (fun h ↦ φ ≫ lift (toUnit S ≫ h) (𝟙 S) ≫
        ModObj.smul (M := (Spec (.of (AddMonoidAlgebra k N))).asOver (Spec (.of k))) (X := S))] :
    let H := (Spec (.of (AddMonoidAlgebra k N))).asOver (Spec (.of k))
    let f : (𝟙_ (Over (Spec (.of k))) ⟶ H) → (U ⟶ S) := fun h ↦
      φ ≫ lift (toUnit S ≫ h) (𝟙 S) ≫ ModObj.smul (M := H) (X := S)
    ∃ _ : ModObj H (widePullback S (fun _ ↦ U) f),
      (∀ g h : 𝟙_ (Over (Spec (.of k))) ⟶ H,
        lift (toUnit (widePullback S (fun _ ↦ U) f) ≫ g) (𝟙 (widePullback S (fun _ ↦ U) f)) ≫
            ModObj.smul (M := H) (X := widePullback S (fun _ ↦ U) f) ≫ WidePullback.π f h =
          WidePullback.π f (g⁻¹ * h)) ∧
      IsModHom H (WidePullback.π f 1 ≫ φ) := by
  intro H f
  obtain ⟨ρ, hρ⟩ := ModObj.exists_monoidHom_aut H S
  obtain ⟨σ, hσ⟩ : ∃ σ : (𝟙_ (Over (Spec (.of k))) ⟶ H) → (S ⟶ S), ∀ h,
      σ h = lift (toUnit S ≫ h) (𝟙 S) ≫ ModObj.smul (M := H) (X := S) := ⟨_, fun _ => rfl⟩
  have hρ' : ∀ h, (ρ h).asIso.hom = σ h := fun h => by rw [hσ]; exact hρ h
  have hf : ∀ h, f h = φ ≫ σ h := fun h => by rw [hσ]
  have hσ1 : σ 1 = 𝟙 S := by
    rw [← hρ', map_one]; rfl
  have hσmul : ∀ g h, σ (g * h) = σ h ≫ σ g := by
    intro g h
    rw [← hρ', ← hρ', ← hρ', map_mul]; rfl
  have hπ : ∀ j, WidePullback.π f j ≫ φ ≫ σ j = WidePullback.base f :=
    fun j => by rw [← hf]; exact WidePullback.π_arrow f j
  have hcond : ∀ g h : 𝟙_ (Over (Spec (.of k))) ⟶ H,
      WidePullback.π f (g⁻¹ * h) ≫ f h = WidePullback.base f ≫ σ g := by
    intro g h
    have e : σ h = σ (g⁻¹ * h) ≫ σ g := by rw [← hσmul, mul_inv_cancel_left]
    rw [hf, e, ← Category.assoc φ, ← Category.assoc, hπ]
  let τ₀ : ∀ g : 𝟙_ (Over (Spec (.of k))) ⟶ H,
      widePullback S (fun _ ↦ U) f ⟶ widePullback S (fun _ ↦ U) f := fun g =>
    WidePullback.lift (WidePullback.base f ≫ σ g) (fun h => WidePullback.π f (g⁻¹ * h))
      (hcond g)
  have hτπ : ∀ g h, τ₀ g ≫ WidePullback.π f h = WidePullback.π f (g⁻¹ * h) :=
    fun g h => by simp [τ₀]
  have hτb : ∀ g, τ₀ g ≫ WidePullback.base f = WidePullback.base f ≫ σ g :=
    fun g => by simp [τ₀]
  have hτ1 : τ₀ 1 = 𝟙 _ := by
    refine WidePullback.hom_ext _ _ _ (fun j => ?_) ?_
    · rw [hτπ]; simp
    · rw [hτb, hσ1]; simp
  have hτmul : ∀ g g', τ₀ (g * g') = τ₀ g' ≫ τ₀ g := by
    intro g g'
    refine WidePullback.hom_ext _ _ _ (fun j => ?_) ?_
    · rw [hτπ, Category.assoc, hτπ, hτπ, mul_inv_rev, mul_assoc]
    · rw [hτb (g * g'), Category.assoc, hτb g, ← Category.assoc, hτb g', Category.assoc, hσmul]
  let τ : (𝟙_ (Over (Spec (.of k))) ⟶ H) →* Aut (widePullback S (fun _ ↦ U) f) :=
    { toFun := fun g => Aut.of ⟨τ₀ g, τ₀ g⁻¹, by rw [← hτmul, inv_mul_cancel, hτ1],
        by rw [← hτmul, mul_inv_cancel, hτ1]⟩
      map_one' := by apply Aut.ext; apply Iso.ext; exact hτ1
      map_mul' := by intro g g'; apply Aut.ext; apply Iso.ext; exact hτmul g g' }
  obtain ⟨m, hact⟩ := exists_modObj_of_monoidHom_aut (widePullback S (fun _ ↦ U) f) τ
  have hact' : ∀ g, lift (toUnit (widePullback S (fun _ ↦ U) f) ≫ g)
      (𝟙 (widePullback S (fun _ ↦ U) f)) ≫
        ModObj.smul (M := H) (X := widePullback S (fun _ ↦ U) f) = τ₀ g := hact
  refine ⟨m, ?_, ?_⟩
  · intro g h
    rw [← Category.assoc, hact', hτπ]
  · refine (isModHom_iff_forall_point_smul_comp (φ := WidePullback.π f 1 ≫ φ)).mpr ?_
    intro h
    have h1 : WidePullback.π f 1 ≫ φ = WidePullback.base f := by
      have := hπ 1
      rw [hσ1] at this
      simpa using this
    rw [← Category.assoc, hact', Category.assoc, ← hσ h, h1, hτb, ← h1, Category.assoc]

end MMP
