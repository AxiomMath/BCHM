module
public import MMP.AlgebraicGeometry.Toroidal.Quotient.EquivariantChart.PointAction
public import Mathlib.AlgebraicGeometry.Group.Affine
public import Mathlib.AlgebraicGeometry.Morphisms.Finite
public import Mathlib.RingTheory.HopfAlgebra.MonoidAlgebra
public import Mathlib.RingTheory.SimpleRing.Principal

/-!
# Stable affine neighbourhoods of fixed points

Let `k` be a field, `N` a finite abelian group and `H = Spec k[N]` the diagonalizable group scheme
over `Spec k` with character group `N`. Let `H` act on a separated `k`-scheme `Z`, and for a
`k`-point `h` of `H` let `σ_h : Z ⟶ Z` be the composite `Z ≅ {h} ×_k Z ⟶ H ×_k Z ⟶ Z` with the
action. If a point `z ∈ Z` satisfies `σ_h(z) = z` for every `k`-point `h`, then `z` has an affine
open neighbourhood `W` with `σ_h(W) = W` for every `h`.

The `k`-points of `H` are the characters `N → kˣ`, of which there are finitely many, and
`h ↦ σ_h` is a homomorphism to the automorphisms of `Z`. For an affine open `U ∋ z`, the open
`W = ⋂_h σ_h(U)` is a finite intersection of affine opens containing `z`, hence affine as `Z` is
separated, and `σ_g(W) = ⋂_h σ_{gh}(U) = W`.

## Main results

* `exists_isAffineOpen_image_smul_eq_of_forall_smul_eq`: a point of a separated `H`-scheme fixed
  by every `k`-point of `H` has an affine open neighbourhood stable under every `k`-point of `H`.

## Implementation notes

* The group `H` is the diagonalizable group scheme `Spec k[N]` of the finite abelian group `N`,
  a group object in schemes over `Spec k` (`AlgebraicGeometry.instGrpObjSpecAsOverSpec`).
  Actions are `CategoryTheory.ModObj` structures.
* A point `h ∈ H` is a `k`-point `𝟙_ (Over (Spec k)) ⟶ H`; the embedding
  `Z ≅ {h} ×_k Z ⟶ H ×_k Z` is `lift (toUnit Z ≫ h) (𝟙 Z)`, and `σ_h` is the underlying morphism
  of schemes of its composite with `CategoryTheory.ModObj.smul`.
* The point `z` is an arbitrary scheme-theoretic point of `Z`, and `σ_h(W)` is the set-theoretic
  image of `W` under `σ_h`.
* The field `k` is arbitrary: the `k`-points of `Spec k[N]`, the characters `N → kˣ`, are finite
  in number over any field.

## References

* [D. Abramovich, K. Karu, *Weak semistable reduction in characteristic 0*]
-/

open CategoryTheory CategoryTheory.Limits MonoidalCategory CartesianMonoidalCategory
  AlgebraicGeometry

open scoped MonObj

universe u

namespace MMP

private theorem finite_points_aux {k : Type u} [Field k] {N : Type u} [AddCommGroup N] [Finite N] :
    Finite (𝟙_ (Over (Spec (.of k))) ⟶
      (Spec (.of (AddMonoidAlgebra k N))).asOver (Spec (.of k))) := by
  classical
  let ρ : (𝟙_ (Over (Spec (.of k))) ⟶
      (Spec (.of (AddMonoidAlgebra k N))).asOver (Spec (.of k))) →
      (CommRingCat.of (AddMonoidAlgebra k N) ⟶ CommRingCat.of k) := fun h =>
    Spec.preimage (h.left : Spec (.of k) ⟶ Spec (.of (AddMonoidAlgebra k N)))
  have hρ : ∀ h, (h.left : Spec (.of k) ⟶ Spec (.of (AddMonoidAlgebra k N))) = Spec.map (ρ h) :=
    fun h => (Spec.map_preimage _).symm
  have hρ1 : ∀ h (c : k), (ρ h).hom (algebraMap k (AddMonoidAlgebra k N) c) = c := by
    intro h c
    have h2 : Spec.map (CommRingCat.ofHom (algebraMap k (AddMonoidAlgebra k N)) ≫ ρ h) =
        Spec.map (𝟙 (CommRingCat.of k)) := by
      rw [Spec.map_comp, ← hρ, Spec.map_id]
      exact Over.w h
    have h3 := Spec.map_injective h2
    exact congr($(h3).hom c)
  have hρ2 : ∀ h, ∀ n : N, (ρ h).hom (AddMonoidAlgebra.single n 1) ^ Nat.card N = 1 := by
    intro h n
    rw [← map_pow, AddMonoidAlgebra.single_pow]
    simp [card_nsmul_eq_zero']
    have : (AddMonoidAlgebra.single (0 : N) (1 : k)) = 1 := rfl
    rw [this, map_one]
  let f : (𝟙_ (Over (Spec (.of k))) ⟶
      (Spec (.of (AddMonoidAlgebra k N))).asOver (Spec (.of k))) →
      (N → {x : k // x ^ Nat.card N = 1}) :=
    fun h n => ⟨(ρ h).hom (AddMonoidAlgebra.single n 1), hρ2 h n⟩
  have hfin : Finite {x : k // x ^ Nat.card N = 1} := by
    have hm : 0 < Nat.card N := Nat.card_pos
    have : Set.Finite {x : k | x ^ Nat.card N = 1} :=
      (Polynomial.nthRoots (Nat.card N) (1 : k)).toFinset.finite_toSet.subset
        (fun x hx => by simpa [Polynomial.mem_nthRoots hm] using hx)
    exact this.to_subtype
  refine Finite.of_injective f fun h h' hh => ?_
  have hr : ρ h = ρ h' := by
    ext1
    refine AddMonoidAlgebra.ringHom_ext ?_ ?_
    · intro c
      exact (hρ1 h c).trans (hρ1 h' c).symm
    · intro n
      exact congr_arg Subtype.val (congr_fun hh n)
  exact Over.OverMorphism.ext (by rw [hρ h, hρ h', hr])

/-- **Stable affine neighbourhoods of fixed points.** Let the finite diagonalizable group
`H = Spec k[N]` act on a separated scheme `Z` over a field `k`, and for a `k`-point `h` of `H` let
`σ_h = act ∘ (h × 𝟙) : Z ⟶ Z`. A point `z` of `Z` with `σ_h(z) = z` for every `h` has an affine
open neighbourhood `W` with `σ_h(W) = W` for every `h`. -/
@[mmp "lem_tzn1_qt_equivariant_neighbourhood_stable_affine"]
public theorem exists_isAffineOpen_image_smul_eq_of_forall_smul_eq {k : Type u} [Field k]
    {N : Type u} [AddCommGroup N] [Finite N] {Z : Over (Spec (.of k))} [Z.left.IsSeparated]
    [ModObj ((Spec (.of (AddMonoidAlgebra k N))).asOver (Spec (.of k))) Z] (z : Z.left)
    (hz : ∀ h : 𝟙_ (Over (Spec (.of k))) ⟶
        (Spec (.of (AddMonoidAlgebra k N))).asOver (Spec (.of k)),
      (lift (toUnit Z ≫ h) (𝟙 Z) ≫
          ModObj.smul (M := (Spec (.of (AddMonoidAlgebra k N))).asOver (Spec (.of k)))
            (X := Z)).left.base z = z) :
    ∃ W : Z.left.Opens, IsAffineOpen W ∧ z ∈ W ∧
      ∀ h : 𝟙_ (Over (Spec (.of k))) ⟶
          (Spec (.of (AddMonoidAlgebra k N))).asOver (Spec (.of k)),
        (lift (toUnit Z ≫ h) (𝟙 Z) ≫
            ModObj.smul (M := (Spec (.of (AddMonoidAlgebra k N))).asOver (Spec (.of k)))
              (X := Z)).left.base '' (W : Set Z.left) = W := by
  classical
  haveI := finite_points_aux (k := k) (N := N)
  obtain ⟨φ, hφ⟩ := ModObj.exists_monoidHom_aut
    (C := Over (Spec (.of k))) ((Spec (.of (AddMonoidAlgebra k N))).asOver (Spec (.of k))) Z
  set P := 𝟙_ (Over (Spec (.of k))) ⟶
    (Spec (.of (AddMonoidAlgebra k N))).asOver (Spec (.of k))
  let σ : P → (Z.left ⟶ Z.left) := fun h => (φ h).asIso.hom.left
  have hσ : ∀ h : P, σ h = (lift (toUnit Z ≫ h) (𝟙 Z) ≫
      ModObj.smul (M := (Spec (.of (AddMonoidAlgebra k N))).asOver (Spec (.of k)))
        (X := Z)).left := fun h => by
    simp only [σ]
    rw [hφ h]
  have hiso : ∀ h : P, IsIso (σ h) := fun h => by
    simp only [σ]
    infer_instance
  have hmul : ∀ (g h : P) (x : Z.left), (σ (g * h)).base x = (σ g).base ((σ h).base x) := by
    intro g h x
    simp only [σ, map_mul]
    rfl
  have hone : ∀ x : Z.left, (σ 1).base x = x := by
    intro x
    simp only [σ, map_one]
    rfl
  have hmemInf : ∀ (U : P → Z.left.Opens) (x : Z.left), x ∈ (⨅ i, U i) ↔ ∀ i, x ∈ U i := by
    intro U x
    rw [← SetLike.mem_coe, TopologicalSpace.Opens.coe_iInf]
    simp
  obtain ⟨U, hUaff, hzU, -⟩ := exists_isAffineOpen_mem_and_subset
    (X := Z.left) (U := ⊤) (x := z) trivial
  let W : Z.left.Opens := ⨅ h : P, (σ h) ⁻¹ᵁ U
  have hW : ∀ x, x ∈ W ↔ ∀ h : P, (σ h).base x ∈ U := fun x => hmemInf _ x
  have hsub : ∀ g : P, (σ g).base '' (W : Set Z.left) ⊆ W := by
    rintro g _ ⟨y, hy, rfl⟩
    rw [SetLike.mem_coe, hW] at hy
    show (σ g).base y ∈ W
    rw [hW]
    intro h
    rw [← hmul]
    exact hy (h * g)
  refine ⟨W, ?_, ?_, ?_⟩
  · haveI : Nonempty P := ⟨1⟩
    exact IsAffineOpen.iInf fun h => by
      haveI := hiso h
      exact hUaff.preimage_of_isIso (σ h)
  · rw [hW]
    intro h
    rw [hσ h, hz h]
    exact hzU
  · intro g
    rw [← hσ g]
    refine Set.Subset.antisymm (hsub g) fun w hw => ?_
    refine ⟨(σ g⁻¹).base w, hsub g⁻¹ ⟨w, hw, rfl⟩, ?_⟩
    rw [← hmul, mul_inv_cancel, hone]

end MMP
