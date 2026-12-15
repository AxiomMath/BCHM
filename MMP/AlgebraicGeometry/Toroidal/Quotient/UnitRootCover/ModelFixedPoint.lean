module
public import MMP.AlgebraicGeometry.DiagonalizableAction.HomogeneousSections

/-!
# Fixed points of diagonalizable group actions on toroidal models

Let `k` be a field, `B` a `k`-scheme, `V ⊆ B` an open subscheme, `E` a set, `u_e ∈ 𝒪(V)` (`e ∈ E`),
`Q` a commutative monoid and `θ : ℕ^E → Q` a homomorphism. For a commutative monoid `P` write
`k[P]` for its monoid algebra and `x^p ∈ k[P]` for the monomial of `p ∈ P`; write
`k[θ] : k[ℕ^E] → k[Q]` for the algebra map induced by `θ`, `𝔸_Q = Spec k[Q]`, `𝔸^E = Spec k[ℕ^E]`
and, for an index type `ι`, `𝔸^ι` for the affine space with coordinates `z_l` (`l ∈ ι`). The
toroidal model is the fibre product `M = V ×_{𝔸^E} 𝔸_Q × 𝔸^ι` formed with `(u_e)_e : V → 𝔸^E` and
`Spec k[θ] : 𝔸_Q → 𝔸^E`, with projections `pr_V : M → V` and `ϖ : M → 𝔸_Q`. For a commutative
monoid `N`, let the diagonalizable group `H = Spec k[N]` act on `M` *through* a homomorphism
`χ : Q → N`: the action commutes with `pr_V`, every pulled-back monomial `ϖ^* x^q` is homogeneous
of degree `χ(q)`, and every `z_l` is invariant. Then a `k`-point `w` of `M` is fixed by `H` if and
only if `χ(q) = 0` for every `q ∈ Q` with `(ϖ^* x^q)(w) ≠ 0`.

The reason is that the orbit map `o_w : H → M, h ↦ h · w` and the constant map at `w` agree after
`pr_V` and on the coordinates `z_l`, while `o_w^* ϖ^* x^q = (ϖ^* x^q)(w) · x^{χ(q)}` in `k[N]`.

## Main results

* `toroidalModel_isFixed_iff`: a `k`-point of `M` is fixed by `H` if and only if every monomial
  not vanishing at it has character `0`.

## Implementation notes

* `H` is the diagonalizable group `Spec k[N]` viewed over `Spec k`; the action is a
  `CategoryTheory.ModObj` structure, closed points are `k`-points
  `𝟙_ (Over (Spec k)) ⟶ M`, and a `k`-point `w` is fixed by `H` when the orbit map
  `H → M, h ↦ h · w` is the constant map at `w`. The value `(ϖ^* x^q)(w)` is the pullback of the
  global section `ϖ^* x^q` along `w`.
* `ℕ^E` is `E →₀ ℕ`, so `𝔸^E = Spec k[ℕ^E]` is the spectrum of `MvPolynomial E k`, and the
  morphism `V → 𝔸^E` is given by the `u_e`.
* Abramovich and Karu [AK00] work over `ℂ` with `H` a finite subgroup of a torus, `V` affine and
  `ι` finite. The statement holds for any field `k`, any commutative monoid `N`, any open `V` and
  any index type `ι` of coordinates, since a morphism to `M` is determined by its components to
  `V`, to `𝔸_Q` and to the coordinates.

## References

* [D. Abramovich, K. Karu, *Weak semistable reduction in characteristic 0*][AK00]
-/

open CategoryTheory CategoryTheory.Limits MonoidalCategory CartesianMonoidalCategory
  AlgebraicGeometry

universe u

namespace MMP

private lemma inj_restrict {Y : Scheme.{u}} (O : Y.Opens) (hO : O = ⊤) (h : O ≤ ⊤) :
    Function.Injective (Y.presheaf.map (homOfLE h).op) := by
  subst hO
  intro x y hxy
  have : (homOfLE h).op = 𝟙 _ := Subsingleton.elim _ _
  rwa [this, Y.presheaf.map_id] at hxy

/-- Two morphisms into `Spec k[Q]` that agree after `Spec k[θ]` and on the monomials `x^q`
are equal, since `k[Q]` is spanned by the `x^q` over the image of `k[ℕ^E]`. -/
private lemma eq_of_forall_monomial {k : Type u} [CommRing k] {E Q : Type u} [AddCommMonoid Q]
    (θ : (E →₀ ℕ) →+ Q) {X : Scheme.{u}} (f g : X ⟶ Spec (.of (AddMonoidAlgebra k Q)))
    (hc : f ≫ Spec.map (CommRingCat.ofHom (AddMonoidAlgebra.mapDomainRingHom k θ)) =
      g ≫ Spec.map (CommRingCat.ofHom (AddMonoidAlgebra.mapDomainRingHom k θ)))
    (hq : ∀ q : Q, f.appTop ((Scheme.ΓSpecIso (.of (AddMonoidAlgebra k Q))).inv
        (AddMonoidAlgebra.of' k Q q)) =
      g.appTop ((Scheme.ΓSpecIso (.of (AddMonoidAlgebra k Q))).inv (AddMonoidAlgebra.of' k Q q))) :
    f = g := by
  have hE : ∀ y : AddMonoidAlgebra k (E →₀ ℕ),
      f.appTop ((Scheme.ΓSpecIso (.of (AddMonoidAlgebra k Q))).inv
        (AddMonoidAlgebra.mapDomainRingHom k θ y)) =
      g.appTop ((Scheme.ΓSpecIso (.of (AddMonoidAlgebra k Q))).inv
        (AddMonoidAlgebra.mapDomainRingHom k θ y)) := by
    intro y
    have h3 := ConcreteCategory.congr_hom
      (Scheme.ΓSpecIso_inv_naturality
        (CommRingCat.ofHom (AddMonoidAlgebra.mapDomainRingHom k θ))) y
    have h4 := ConcreteCategory.congr_hom (congrArg Scheme.Hom.appTop hc)
      ((Scheme.ΓSpecIso (.of (AddMonoidAlgebra k (E →₀ ℕ)))).inv y)
    simp only [Scheme.Hom.comp_appTop, CommRingCat.comp_apply] at h4
    have h5 : (Scheme.Hom.appTop (Spec.map
        (CommRingCat.ofHom (AddMonoidAlgebra.mapDomainRingHom k θ))))
        ((Scheme.ΓSpecIso (.of (AddMonoidAlgebra k (E →₀ ℕ)))).inv y) =
        (Scheme.ΓSpecIso (.of (AddMonoidAlgebra k Q))).inv
          (AddMonoidAlgebra.mapDomainRingHom k θ y) := h3.symm
    rw [h5] at h4
    exact h4
  apply ext_to_Spec
  refine CommRingCat.hom_ext (RingHom.ext fun x => ?_)
  show f.appTop ((Scheme.ΓSpecIso (.of (AddMonoidAlgebra k Q))).inv x) =
    g.appTop ((Scheme.ΓSpecIso (.of (AddMonoidAlgebra k Q))).inv x)
  induction x using AddMonoidAlgebra.induction_linear with
  | zero => simp
  | add x y hx hy => simp only [map_add, hx, hy]
  | single q c =>
    have : (AddMonoidAlgebra.single q c : AddMonoidAlgebra k Q) =
        AddMonoidAlgebra.mapDomainRingHom k θ (AddMonoidAlgebra.single 0 c) *
          AddMonoidAlgebra.of' k Q q := by
      simp [AddMonoidAlgebra.of', AddMonoidAlgebra.single_mul_single]
    rw [this, map_mul, map_mul, map_mul, hE, hq]

/-- A constant `t` of `Spec k` pulled back to `Spec k[N]` is fixed by the monomial `x^n` if and
only if `t = 0` or `n = 0`. -/
private lemma monomial_mul_const_iff {k : Type u} [Field k] {N : Type u} [AddCommMonoid N] (n : N)
    (t : Γ(Spec (.of k), ⊤)) :
    (Scheme.ΓSpecIso (.of (AddMonoidAlgebra k N))).inv (AddMonoidAlgebra.of' k N n) *
        (Spec.map (CommRingCat.ofHom (algebraMap k (AddMonoidAlgebra k N)))).appTop t =
      (Spec.map (CommRingCat.ofHom (algebraMap k (AddMonoidAlgebra k N)))).appTop t ↔
    (t ≠ 0 → n = 0) := by
  obtain ⟨r, rfl⟩ : ∃ r : k, t = (Scheme.ΓSpecIso (.of k)).inv r :=
    ⟨(Scheme.ΓSpecIso (.of k)).hom t, by simp⟩
  have h3 : (Spec.map (CommRingCat.ofHom (algebraMap k (AddMonoidAlgebra k N)))).appTop
      ((Scheme.ΓSpecIso (.of k)).inv r) = (Scheme.ΓSpecIso (.of (AddMonoidAlgebra k N))).inv
        (algebraMap k (AddMonoidAlgebra k N) r) :=
    (ConcreteCategory.congr_hom (Scheme.ΓSpecIso_inv_naturality
      (CommRingCat.ofHom (algebraMap k (AddMonoidAlgebra k N)))) r).symm
  have hinj : ∀ (R : CommRingCat.{u}), Function.Injective (Scheme.ΓSpecIso R).inv.hom :=
    fun R x y h => by simpa using congrArg (Scheme.ΓSpecIso R).hom h
  have hne : ((Scheme.ΓSpecIso (.of k)).inv r ≠ 0) ↔ r ≠ 0 := by
    rw [ne_eq, ne_eq, ← (hinj (.of k)).eq_iff, map_zero]
  rw [h3, ← map_mul, (hinj _).eq_iff, hne]
  have h : algebraMap k (AddMonoidAlgebra k N) r = AddMonoidAlgebra.single 0 r := by
    simp [AddMonoidAlgebra.coe_algebraMap]
  rw [h]
  by_cases hr : r = 0
  · simp [hr]
  · simp only [AddMonoidAlgebra.of', MonoidHom.coe_mk, OneHom.coe_mk,
      AddMonoidAlgebra.single_mul_single, ne_eq, hr, not_false_eq_true, forall_const, one_mul]
    rw [add_zero]
    exact ⟨(AddMonoidAlgebra.single_left_inj hr).1, fun h => by rw [h]⟩

/-- A global section homogeneous of degree `χ` satisfies `act^* x = pr₁^* χ · pr₂^* x`. -/
private lemma smul_appTop_of_mem {k : Type u} [Field k] {M : Type u} [AddCommMonoid M] (χ : M)
    (X : Over (Spec (.of k)))
    [ModObj ((Spec (.of (AddMonoidAlgebra k M))).asOver (Spec (.of k))) X]
    (x : Γ(X.left, ⊤)) (hx : x ∈ homogeneousSections χ X ⊤)
    (y : Γ(((Spec (.of (AddMonoidAlgebra k M))).asOver (Spec (.of k))).left, ⊤))
    (hy : y = (Scheme.ΓSpecIso (.of (AddMonoidAlgebra k M))).inv (AddMonoidAlgebra.of' k M χ)) :
    (ModObj.smul (M := (Spec (.of (AddMonoidAlgebra k M))).asOver (Spec (.of k)))
        (X := X)).left.appTop x =
      (fst ((Spec (.of (AddMonoidAlgebra k M))).asOver (Spec (.of k))) X).left.appTop y *
      (snd ((Spec (.of (AddMonoidAlgebra k M))).asOver (Spec (.of k))) X).left.appTop x := by
  subst hy
  unfold homogeneousSections at hx
  change _ = _ at hx
  simp only [AddMonoidHom.coe_comp, Function.comp_apply, AddMonoidHom.coe_mulLeft,
    CommRingCat.hom_comp, RingHom.coe_comp, RingHom.toAddMonoidHom_eq_coe] at hx
  refine inj_restrict
    ((ModObj.smul (M := (Spec (.of (AddMonoidAlgebra k M))).asOver (Spec (.of k))) (X := X)).left
        ⁻¹ᵁ ⊤ ⊓
      (snd ((Spec (.of (AddMonoidAlgebra k M))).asOver (Spec (.of k))) X).left ⁻¹ᵁ ⊤)
    (by simp) le_top ?_
  rw [map_mul]
  exact hx

/-- **Fixed points on a model with an action through `χ`.** Let `H = Spec k[N]` act on the model
`M = V ×_{𝔸^E} 𝔸_Q × 𝔸^ι` (formed with `u : V → 𝔸^E` and `Spec k[θ]`) through `χ : Q → N`: the
action commutes with `pr_V`, `ϖ^* x^q` is homogeneous of degree `χ(q)` and the coordinates of
`𝔸^ι` are invariant. Then a `k`-point `w` of `M` is fixed by `H` if and only if `χ(q) = 0` for
every `q ∈ Q` with `(ϖ^* x^q)(w) ≠ 0`. -/
@[mmp "lem_tzn1_qt_drop_units_model_fixed_point"]
public theorem toroidalModel_isFixed_iff {k : Type u} [Field k] {N : Type u} [AddCommMonoid N]
    {B : Scheme.{u}} (sB : B ⟶ Spec (.of k)) (V : B.Opens) {E : Type u} (u : E → Γ(B, V))
    (Q : Type u) [AddCommMonoid Q] (θ : (E →₀ ℕ) →+ Q) (χ : Q →+ N) (ι : Type u) :
    -- the group `H = Spec k[N]`
    let G := (Spec (.of (AddMonoidAlgebra k N))).asOver (Spec (.of k))
    -- the morphism `u : V ⟶ 𝔸^E`
    let a : V.toScheme ⟶ Spec (.of (AddMonoidAlgebra k (E →₀ ℕ))) :=
      V.toScheme.toSpecΓ ≫ Spec.map (CommRingCat.ofHom
        (MvPolynomial.eval₂Hom ((Scheme.ΓSpecIso (.of k)).inv ≫ (V.ι ≫ sB).appTop).hom
          fun e : E ↦ V.topIso.inv (u e)) :
          CommRingCat.of (AddMonoidAlgebra k (E →₀ ℕ)) ⟶ Γ(V.toScheme, ⊤))
    -- the morphism `𝔸_Q ⟶ 𝔸^E` induced by `θ`
    let c : Spec (.of (AddMonoidAlgebra k Q)) ⟶ Spec (.of (AddMonoidAlgebra k (E →₀ ℕ))) :=
      Spec.map (CommRingCat.ofHom (AddMonoidAlgebra.mapDomainRingHom k θ))
    -- the projection `pr_V : M ⟶ V ⊆ B`
    let prV : 𝔸(ι; pullback a c) ⟶ B :=
      (𝔸(ι; pullback a c) ↘ pullback a c) ≫ pullback.fst a c ≫ V.ι
    -- the projection `ϖ : M ⟶ 𝔸_Q`
    let prQ : 𝔸(ι; pullback a c) ⟶ Spec (.of (AddMonoidAlgebra k Q)) :=
      (𝔸(ι; pullback a c) ↘ pullback a c) ≫ pullback.snd a c
    ∀ [ModObj G (Over.mk (prV ≫ sB))],
      -- `H` acts trivially on `V`
      (ModObj.smul (M := G) (X := Over.mk (prV ≫ sB))).left ≫
          (𝔸(ι; pullback a c) ↘ pullback a c) ≫ pullback.fst a c =
        (snd G (Over.mk (prV ≫ sB))).left ≫
          (𝔸(ι; pullback a c) ↘ pullback a c) ≫ pullback.fst a c →
      -- `H` acts on `x^q` through the character `χ(q)`
      (∀ q : Q, prQ.appTop ((Scheme.ΓSpecIso (.of (AddMonoidAlgebra k Q))).inv
          (AddMonoidAlgebra.of' k Q q)) ∈ homogeneousSections (χ q) (Over.mk (prV ≫ sB)) ⊤) →
      -- `H` acts trivially on `𝔸^ι`
      (∀ l : ι, AffineSpace.coord (pullback a c) l ∈
          homogeneousSections (0 : N) (Over.mk (prV ≫ sB)) ⊤) →
      ∀ w : 𝟙_ (Over (Spec (.of k))) ⟶ Over.mk (prV ≫ sB),
        -- `w` is fixed by `H`
        (lift (𝟙 G) (toUnit G ≫ w) ≫ ModObj.smul (M := G) (X := Over.mk (prV ≫ sB)) =
            toUnit G ≫ w ↔
          ∀ q : Q, w.left.appTop (prQ.appTop ((Scheme.ΓSpecIso (.of (AddMonoidAlgebra k Q))).inv
            (AddMonoidAlgebra.of' k Q q))) ≠ 0 → χ q = 0) := by
  intro G a c prV prQ _ h1 h2 h3 w
  have hℓ1 : (lift (𝟙 G) (toUnit G ≫ w)).left ≫ (fst G (Over.mk (prV ≫ sB))).left = 𝟙 _ := by
    have := congrArg CommaMorphism.left (lift_fst (𝟙 G) (toUnit G ≫ w))
    simpa using this
  have hℓ2 : (lift (𝟙 G) (toUnit G ≫ w)).left ≫ (snd G (Over.mk (prV ≫ sB))).left =
      (toUnit G ≫ w).left := by
    have := congrArg CommaMorphism.left (lift_snd (𝟙 G) (toUnit G ≫ w))
    simpa using this
  have hV : (lift (𝟙 G) (toUnit G ≫ w) ≫ ModObj.smul (M := G) (X := Over.mk (prV ≫ sB))).left ≫
        (𝔸(ι; pullback a c) ↘ pullback a c) ≫ pullback.fst a c =
      (toUnit G ≫ w).left ≫ (𝔸(ι; pullback a c) ↘ pullback a c) ≫ pullback.fst a c := by
    rw [Over.comp_left, Category.assoc, h1, ← Category.assoc, hℓ2]
  have e1 : ∀ y, (lift (𝟙 G) (toUnit G ≫ w)).left.appTop
      ((fst G (Over.mk (prV ≫ sB))).left.appTop y) = y := by
    intro y
    rw [← CommRingCat.comp_apply, ← Scheme.Hom.comp_appTop, hℓ1]
    simp
  have e2 : ∀ y, (lift (𝟙 G) (toUnit G ≫ w)).left.appTop
      ((snd G (Over.mk (prV ≫ sB))).left.appTop y) =
      (toUnit G).left.appTop (w.left.appTop y) := by
    intro y
    rw [← CommRingCat.comp_apply, ← Scheme.Hom.comp_appTop, hℓ2, Over.comp_left,
      Scheme.Hom.comp_appTop, CommRingCat.comp_apply]
  have hq : ∀ (q : Q) (y : Γ(G.left, ⊤)),
      y = (Scheme.ΓSpecIso (.of (AddMonoidAlgebra k N))).inv (AddMonoidAlgebra.of' k N (χ q)) →
      (lift (𝟙 G) (toUnit G ≫ w) ≫
      ModObj.smul (M := G) (X := Over.mk (prV ≫ sB))).left.appTop
        (prQ.appTop ((Scheme.ΓSpecIso (.of (AddMonoidAlgebra k Q))).inv
          (AddMonoidAlgebra.of' k Q q))) =
      y * (toUnit G).left.appTop (w.left.appTop (prQ.appTop ((Scheme.ΓSpecIso
          (.of (AddMonoidAlgebra k Q))).inv (AddMonoidAlgebra.of' k Q q)))) := by
    intro q y hy
    rw [Over.comp_left, Scheme.Hom.comp_appTop, CommRingCat.comp_apply,
      smul_appTop_of_mem _ _ _ (h2 q) y hy, map_mul, e1, e2]
  have hz : ∀ l : ι, (lift (𝟙 G) (toUnit G ≫ w) ≫
      ModObj.smul (M := G) (X := Over.mk (prV ≫ sB))).left.appTop
        (AffineSpace.coord (pullback a c) l) =
      (toUnit G).left.appTop (w.left.appTop (AffineSpace.coord (pullback a c) l)) := by
    intro l
    have h0 : AddMonoidAlgebra.of' k N (0 : N) = 1 := by
      simp [AddMonoidAlgebra.of', AddMonoidAlgebra.one_def]
    have hy : (1 : Γ(G.left, ⊤)) =
        (Scheme.ΓSpecIso (.of (AddMonoidAlgebra k N))).inv (AddMonoidAlgebra.of' k N 0) := by
      rw [h0]; exact (map_one _).symm
    rw [Over.comp_left, Scheme.Hom.comp_appTop, CommRingCat.comp_apply,
      smul_appTop_of_mem _ _ _ (h3 l) 1 hy, map_mul, map_one, map_one, one_mul, e2]
  have hpc : prQ ≫ c = (𝔸(ι; pullback a c) ↘ pullback a c) ≫ pullback.fst a c ≫ a := by
    simp only [prQ, Category.assoc, pullback.condition]
  set o := lift (𝟙 G) (toUnit G ≫ w) ≫ ModObj.smul (M := G) (X := Over.mk (prV ≫ sB)) with ho
  constructor
  · intro h q hne
    have h' := congrArg (fun f => f.left.appTop (prQ.appTop ((Scheme.ΓSpecIso
      (.of (AddMonoidAlgebra k Q))).inv (AddMonoidAlgebra.of' k Q q)))) h
    simp only at h'
    rw [hq q _ rfl, Over.comp_left, Scheme.Hom.comp_appTop, CommRingCat.comp_apply] at h'
    exact (monomial_mul_const_iff (χ q) _).1 h' hne
  · intro hall
    apply Over.OverMorphism.ext
    apply AffineSpace.hom_ext
    · apply pullback.hom_ext
      · simpa only [Category.assoc] using hV
      · have key : o.left ≫ prQ = (toUnit G ≫ w).left ≫ prQ := by
          apply eq_of_forall_monomial θ
          · calc (o.left ≫ prQ) ≫ c
                = (o.left ≫ (𝔸(ι; pullback a c) ↘ pullback a c) ≫ pullback.fst a c) ≫ a := by
                  simp only [Category.assoc, hpc]
              _ = ((toUnit G ≫ w).left ≫ (𝔸(ι; pullback a c) ↘ pullback a c) ≫
                    pullback.fst a c) ≫ a := by rw [hV]
              _ = ((toUnit G ≫ w).left ≫ prQ) ≫ c := by
                  simp only [Category.assoc, hpc]
          · intro q
            simp only [Scheme.Hom.comp_appTop, CommRingCat.comp_apply]
            rw [hq q _ rfl, Over.comp_left, Scheme.Hom.comp_appTop, CommRingCat.comp_apply]
            exact (monomial_mul_const_iff (χ q) _).2 (hall q)
        simpa only [prQ, Category.assoc] using key
    · intro l
      rw [hz l, Over.comp_left, Scheme.Hom.comp_appTop, CommRingCat.comp_apply]

end MMP
