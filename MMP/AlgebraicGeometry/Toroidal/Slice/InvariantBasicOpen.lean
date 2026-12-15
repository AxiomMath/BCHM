module
public import MMP.AlgebraicGeometry.Toroidal.Slice.HomogeneousEigenvectors
public import MMP.AlgebraicGeometry.Toroidal.Quotient.EquivariantChart.PointAction

/-!
# An invariant basic open inside a neighbourhood of a fixed point

Let `H` be a finite diagonalizable group over an algebraically closed field `k` of
characteristic zero, acting on an affine `k`-scheme `X = Spec A`. For a `k`-point `h` of `H` let
`σ_h : X → X` be the composite of `X ≅ {h} × X ↪ H × X` with the action. Let `x` be a `k`-point
of `X` with `σ_h(x) = x` for every `h`, and let `Ω` be an open neighbourhood of `x`. Then there
is an invariant `g ∈ A_0` with `g(x) ≠ 0` and `D(g) ⊆ Ω`: choose `a ∈ A` with
`x ∈ D(a) ⊆ Ω` and take `g = ∏_h σ_h^* a`.

## Main results

* `exists_mem_homogeneousSections_zero_basicOpen_le`: there is an invariant `g` with
  `g(x) ≠ 0` and `D(g) ⊆ Ω`.

## Implementation notes

* The group `H` is `Spec k[N]` over `Spec k` for a finite abelian group `N = X(H)`, and the
  action is a `CategoryTheory.ModObj` structure on `X`, viewed as an object of `Over (Spec k)`.
  The `k`-points of `H` are the morphisms `𝟙_ _ ⟶ H` and the closed point `x` with residue field
  `k` is a `k`-point `x : 𝟙_ _ ⟶ X`. The morphism `σ_h` is
  `lift (toUnit X ≫ h) (𝟙 X) ≫ ModObj.smul`.
* `A = Γ(X, ⊤)`, the invariants are `homogeneousSections 0 X ⊤`, `D(g)` is
  `Scheme.basicOpen`, and `g(x) ≠ 0` says that the pullback of `g` along `x` is a nonzero element
  of `Γ(Spec k, ⊤)`.
* The field `k` is any algebraically closed field of characteristic zero rather than `ℂ`; this is
  what makes the `k`-points of `H` exhaust `H`.

## References

* [D. Abramovich, M. Temkin, *Torification of diagonalizable group actions on toroidal schemes*],
  arXiv:1407.2629
-/

open CategoryTheory MonoidalCategory CartesianMonoidalCategory AlgebraicGeometry

universe u

namespace MMP

private lemma prod_aux {X : Scheme.{u}} {P : Type*} [Group P] [Fintype P] (σ : P → (X ⟶ X))
    (h1 : σ 1 = 𝟙 X) (hm : ∀ h h', σ (h * h') = σ h' ≫ σ h) (a : Γ(X, ⊤)) :
    (∀ h', (σ h').appTop (∏ h, (σ h).appTop a) = ∏ h, (σ h).appTop a) ∧
    X.basicOpen (∏ h, (σ h).appTop a) ≤ X.basicOpen a ∧
    ∀ {Y : Scheme.{u}} (x : Y ⟶ X), (∀ h, x ≫ σ h = x) →
      x.appTop (∏ h, (σ h).appTop a) = (x.appTop a) ^ (Fintype.card P) := by
  classical
  refine ⟨fun h' => ?_, ?_, fun x hx => ?_⟩
  · show (σ h').appTop.hom _ = _
    rw [map_prod]
    refine Fintype.prod_equiv (Equiv.mulRight h') _ _ fun h => ?_
    show (σ h').appTop ((σ h).appTop a) = (σ (h * h')).appTop a
    rw [hm, Scheme.Hom.comp_appTop]
    rfl
  · rw [← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ 1), Scheme.basicOpen_mul]
    refine inf_le_of_left_le ?_
    rw [h1]
    exact le_rfl
  · show x.appTop.hom _ = _
    rw [map_prod]
    have : ∀ h, x.appTop ((σ h).appTop a) = x.appTop a := fun h => by
      have := congrArg Scheme.Hom.appTop (hx h)
      rw [Scheme.Hom.comp_appTop] at this
      exact ConcreteCategory.congr_hom this a
    simp only [this]
    simp

private lemma map_homOfLE_top {X : Scheme.{u}} (h : (⊤ : X.Opens) ≤ ⊤) (s : Γ(X, ⊤)) :
    X.presheaf.map (homOfLE h).op s = s := by
  have : homOfLE h = 𝟙 _ := rfl
  rw [this]
  simp

private lemma appTop_ne_zero_of_mem_basicOpen {X Y : Scheme.{u}} (f : Y ⟶ X) (a : Γ(X, ⊤))
    (y : Y) (hy : f y ∈ X.basicOpen a) : f.appTop a ≠ 0 := by
  intro h
  have : y ∈ f ⁻¹ᵁ X.basicOpen a := hy
  rw [Scheme.preimage_basicOpen_top, h, Scheme.basicOpen_zero] at this
  exact this

open scoped MonObj in
/-- **An invariant basic open inside a neighbourhood of a fixed point.** Let `H = Spec k[N]`
(`N` finite, `k` algebraically closed of characteristic zero) act on an affine `k`-scheme `X`,
let `x` be a `k`-point of `X` fixed by every `σ_h = lift (toUnit X ≫ h) (𝟙 X) ≫ ModObj.smul`,
`h` a `k`-point of `H`, and let `Ω` be an open neighbourhood of `x`. Then there is an invariant
global section `g` with `g(x) ≠ 0` and `D(g) ⊆ Ω`. -/
@[mmp "lem_tzn1_qt_slice_pullback_invariant_basic_open"]
public theorem exists_mem_homogeneousSections_zero_basicOpen_le {k : Type u} [Field k]
    [IsAlgClosed k] [CharZero k] {N : Type u} [AddCommGroup N] [Finite N]
    (X : Over (Spec (.of k))) [IsAffine X.left]
    [ModObj ((Spec (.of (AddMonoidAlgebra k N))).asOver (Spec (.of k))) X]
    (x : 𝟙_ (Over (Spec (.of k))) ⟶ X)
    (hx : ∀ h : 𝟙_ (Over (Spec (.of k))) ⟶
        (Spec (.of (AddMonoidAlgebra k N))).asOver (Spec (.of k)),
      x ≫ lift (toUnit X ≫ h) (𝟙 X) ≫
        ModObj.smul (M := (Spec (.of (AddMonoidAlgebra k N))).asOver (Spec (.of k))) (X := X) = x)
    (Ω : X.left.Opens) (hxΩ : x.left (IsLocalRing.closedPoint k) ∈ Ω) :
    ∃ g : Γ(X.left, ⊤), g ∈ homogeneousSections (0 : N) X ⊤ ∧ x.left.appTop g ≠ 0 ∧
      X.left.basicOpen g ≤ Ω := by
  classical
  haveI : NeZero (AddMonoid.exponent N) := ⟨AddMonoid.exponent_ne_zero_of_finite⟩
  haveI : HasEnoughRootsOfUnity k (AddMonoid.exponent N) := inferInstance
  haveI : Finite (𝟙_ (Over (Spec (.of k))) ⟶
      (Spec (.of (AddMonoidAlgebra k N))).asOver (Spec (.of k))) :=
    Finite.of_injective _
      (Helpers_lem_tzn1_qt_equivariant_neighbourhood_action_from_automorphisms.ptAlg_bijective
        (k := k) (N := N)).1
  haveI := Fintype.ofFinite (𝟙_ (Over (Spec (.of k))) ⟶
      (Spec (.of (AddMonoidAlgebra k N))).asOver (Spec (.of k)))
  obtain ⟨φ, hφ⟩ := ModObj.exists_monoidHom_aut
    ((Spec (.of (AddMonoidAlgebra k N))).asOver (Spec (.of k))) X
  set τ : (𝟙_ (Over (Spec (.of k))) ⟶
      (Spec (.of (AddMonoidAlgebra k N))).asOver (Spec (.of k))) → (X ⟶ X) := fun h =>
    lift (toUnit X ≫ h) (𝟙 X) ≫
      ModObj.smul (M := (Spec (.of (AddMonoidAlgebra k N))).asOver (Spec (.of k))) (X := X)
    with hτ
  have hτ1 : τ 1 = 𝟙 X := by
    rw [hτ]; simp only
    rw [← hφ 1, map_one]; rfl
  have hτm : ∀ h h', τ (h * h') = τ h' ≫ τ h := by
    intro h h'
    simp only [hτ]
    rw [← hφ, ← hφ, ← hφ, map_mul]; rfl
  obtain ⟨a, haΩ, hxa⟩ := (isAffineOpen_top X.left).exists_basicOpen_le
    (V := Ω) ⟨_, hxΩ⟩ (Set.mem_univ _)
  obtain ⟨h1, h2, h3⟩ := prod_aux (fun h => (τ h).left)
    (by simp [hτ1]) (fun h h' => by simp [hτm]) a
  refine ⟨∏ h, ((τ h).left).appTop a, ?_, ?_, h2.trans haΩ⟩
  · rw [mem_homogeneousSections_iff_forall_app_eq_mul X ⊤ (fun h => rfl)]
    intro h'
    have e1 : (AddMonoidAlgebra.of' k N (0 : N)) = 1 := rfl
    rw [e1]
    have e2 : ∀ {Y Z : Scheme.{u}} (f : Y ⟶ Z), f.appTop (1 : Γ(Z, ⊤)) = 1 :=
      fun f => map_one f.appTop.hom
    simp only [map_one, one_mul]
    erw [e2, map_one, one_mul]
    refine Eq.trans ?_ (h1 h')
    exact map_homOfLE_top _ _
  · have hmem : (IsLocalRing.closedPoint k) ∈ x.left ⁻¹ᵁ X.left.basicOpen
        (∏ h, ((τ h).left).appTop a) := by
      rw [Scheme.preimage_basicOpen_top,
        h3 x.left (fun h => by rw [← Over.comp_left]; exact congrArg _ (hx h)),
        Scheme.basicOpen_pow _ _ Fintype.card_pos, ← Scheme.preimage_basicOpen_top]
      exact hxa
    exact appTop_ne_zero_of_mem_basicOpen x.left _ _ hmem

end MMP
