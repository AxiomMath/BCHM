module
public import MMP.AlgebraicGeometry.DiagonalizableAction.HomogeneousSections

/-!
# Degrees on an invariant basic open

Let `k` be a field, let `M` be a commutative monoid, and let the diagonalizable group
`H = Spec k[M]` act on an affine `k`-scheme `X = Spec A`. For `λ ∈ M`, let `A_λ ⊆ A` be the
subgroup of functions homogeneous of degree `λ` for the action of `H`, and let `g ∈ A_0` be an
invariant function. Then the basic open `D(g) = Spec A_g` is `H`-stable, and for every `λ ∈ M` the
degree-`λ` part of `A_g` is `(A_g)_λ = {a / gⁿ : a ∈ A_λ, n ≥ 0}`; that is, a section `s ∈ A_g` is
homogeneous of degree `λ` if and only if `s · gⁿ` is the restriction of some `a ∈ A_λ` for some
`n`.

## Main results

* `mem_homogeneousSections_basicOpen_iff`: `s ∈ homogeneousSections λ X D(g)` if and only if
  `a|_{D(g)} = s · (g|_{D(g)})ⁿ` for some `a ∈ homogeneousSections λ X ⊤` and some `n`.

## Implementation notes

* The group is `Spec k[M]` over `Spec k`, the action is a `CategoryTheory.ModObj` structure on
  `X`, viewed as an object of `Over (Spec k)`, and `A = Γ(X, ⊤)`. The degree-`λ` part of the
  sections over an `H`-stable open `U` is `homogeneousSections λ X U`, so `A_λ` is
  `homogeneousSections λ X ⊤`, and `D(g)` is `Scheme.basicOpen`.
* The equality of sets `(A_g)_λ = {a / gⁿ}` is stated elementwise: since `g` is a unit on `D(g)`,
  `s = a / gⁿ` is the equation `a|_{D(g)} = s · gⁿ`.
* For the action map `act : Spec k[M] × X → X` and the projection `pr : Spec k[M] × X → X`,
  invariance of `g` means `act^* g = pr^* g`, so the open `act⁻¹ D(g) ∩ pr⁻¹ D(g)` of the affine
  scheme `Spec k[M] × X` is its basic open `D(pr^* g)`.

## References

* [D. Abramovich, M. Temkin, *Torification of diagonalizable group actions on toroidal schemes*],
  arXiv:1407.2629
-/

open CategoryTheory MonoidalCategory CartesianMonoidalCategory AlgebraicGeometry

universe u

namespace MMP

section Aux

open Opposite

private lemma res_app_nat {X Y : Scheme.{u}} (a : Y ⟶ X) (V : X.Opens) (O : Y.Opens)
    (h : O ≤ a ⁻¹ᵁ V) (x : Γ(X, ⊤)) :
    (a.app V ≫ Y.presheaf.map (homOfLE h).op) (X.presheaf.map (homOfLE (le_top : V ≤ ⊤)).op x) =
      Y.presheaf.map (homOfLE (le_top : O ≤ ⊤)).op (a.appTop x) := by
  have := a.naturality (homOfLE (le_top : V ≤ ⊤)).op
  have h2 := ConcreteCategory.congr_hom this x
  simp only [CommRingCat.comp_apply] at h2 ⊢
  rw [h2, ← CommRingCat.comp_apply, ← Y.presheaf.map_comp]
  rfl

private lemma restrict_injective_of_eq_top {Z : Scheme.{u}} {U : Z.Opens} (h : U = ⊤) :
    Function.Injective (Z.presheaf.map (homOfLE (le_top : U ≤ ⊤)).op) := by
  subst h
  have : (homOfLE (le_top : (⊤ : Z.Opens) ≤ ⊤)) = 𝟙 _ := rfl
  rw [this, op_id, CategoryTheory.Functor.map_id]
  exact Function.injective_id

private lemma top_iff {X Y : Scheme.{u}} (a pr : Y ⟶ X) (c0 : Γ(Y, ⊤)) (x : Γ(X, ⊤)) :
    (a.app ⊤ ≫ Y.presheaf.map (homOfLE (inf_le_left : a ⁻¹ᵁ ⊤ ⊓ pr ⁻¹ᵁ ⊤ ≤ a ⁻¹ᵁ ⊤)).op) x =
      Y.presheaf.map (homOfLE (le_top : a ⁻¹ᵁ ⊤ ⊓ pr ⁻¹ᵁ ⊤ ≤ ⊤)).op c0 *
        (pr.app ⊤ ≫ Y.presheaf.map (homOfLE (inf_le_right : a ⁻¹ᵁ ⊤ ⊓ pr ⁻¹ᵁ ⊤ ≤ pr ⁻¹ᵁ ⊤)).op) x ↔
      a.appTop x = c0 * pr.appTop x := by
  have hO : (a ⁻¹ᵁ ⊤ ⊓ pr ⁻¹ᵁ ⊤ : Y.Opens) = ⊤ := by simp
  refine ⟨fun h => restrict_injective_of_eq_top hO ?_, fun h => ?_⟩
  · simp only [map_mul]
    exact h
  · have := congrArg (Y.presheaf.map (homOfLE (le_top : (a ⁻¹ᵁ ⊤ ⊓ pr ⁻¹ᵁ ⊤ : Y.Opens) ≤ ⊤)).op) h
    simp only [map_mul] at this
    exact this

private lemma isUnit_restrict_of_le_basicOpen {Y : Scheme.{u}} (h : Γ(Y, ⊤)) (O : Y.Opens)
    (hO : O ≤ Y.basicOpen h) :
    IsUnit (Y.presheaf.map (homOfLE (le_top : O ≤ ⊤)).op h) := by
  have u : IsUnit (Y.presheaf.map (homOfLE (Y.basicOpen_le h)).op h) :=
    RingedSpace.isUnit_res_basicOpen Y.toRingedSpace h
  have e : Y.presheaf.map (homOfLE (le_top : O ≤ ⊤)).op h =
      (Y.presheaf.map (homOfLE hO).op) (Y.presheaf.map (homOfLE (Y.basicOpen_le h)).op h) := by
    rw [← CommRingCat.comp_apply, ← Y.presheaf.map_comp]; rfl
  rw [e]
  exact u.map (Y.presheaf.map (homOfLE hO).op).hom

private lemma exists_of_restrict_eq {X Y : Scheme.{u}} [IsAffine X] [IsAffine Y] (a pr : Y ⟶ X)
    (c0 : Γ(Y, ⊤)) (g : Γ(X, ⊤)) (hg : a.appTop g = pr.appTop g) (h : Γ(Y, ⊤))
    (hh : h = pr.appTop g) (O : Y.Opens) (hOa : O ≤ a ⁻¹ᵁ X.basicOpen g)
    (hOp : O ≤ pr ⁻¹ᵁ X.basicOpen g) (hO2 : Y.basicOpen h ≤ O) (s : Γ(X, X.basicOpen g))
    (E : (a.app (X.basicOpen g) ≫ Y.presheaf.map (homOfLE hOa).op) s =
      Y.presheaf.map (homOfLE (le_top : O ≤ ⊤)).op c0 *
        (pr.app (X.basicOpen g) ≫ Y.presheaf.map (homOfLE hOp).op) s) :
    ∃ b : Γ(X, ⊤), a.appTop b = c0 * pr.appTop b ∧ ∃ n : ℕ,
      X.presheaf.map (homOfLE (le_top : X.basicOpen g ≤ ⊤)).op b =
        s * X.presheaf.map (homOfLE (le_top : X.basicOpen g ≤ ⊤)).op g ^ n := by
  have hga := res_app_nat a (X.basicOpen g) O hOa g
  have hgp := res_app_nat pr (X.basicOpen g) O hOp g
  rw [hg, ← hh] at hga
  rw [← hh] at hgp
  haveI := (isAffineOpen_top X).isLocalization_basicOpen g
  obtain ⟨⟨b0, ⟨_, n, rfl⟩⟩, hb0⟩ := IsLocalization.surj (Submonoid.powers g) s
  have hb0' : X.presheaf.map (homOfLE (le_top : X.basicOpen g ≤ ⊤)).op b0 =
      s * X.presheaf.map (homOfLE (le_top : X.basicOpen g ≤ ⊤)).op g ^ n := by
    have := hb0.symm
    rw [map_pow] at this
    exact this
  obtain ⟨t, ht⟩ : ∃ t : Γ(Y, ⊤), t = a.appTop b0 - c0 * pr.appTop b0 := ⟨_, rfl⟩
  have ha0 := res_app_nat a (X.basicOpen g) O hOa b0
  have hp0 := res_app_nat pr (X.basicOpen g) O hOp b0
  have ht0 : Y.presheaf.map (homOfLE (le_top : O ≤ ⊤)).op t = 0 := by
    rw [ht, map_sub, map_mul, ← ha0, ← hp0, hb0']
    simp only [map_mul, map_pow]
    rw [hga, hgp, E]
    ring
  have ht1 : Y.presheaf.map (homOfLE (le_top : Y.basicOpen h ≤ ⊤)).op t = 0 := by
    have : Y.presheaf.map (homOfLE (le_top : Y.basicOpen h ≤ ⊤)).op t =
        Y.presheaf.map (homOfLE hO2).op (Y.presheaf.map (homOfLE (le_top : O ≤ ⊤)).op t) := by
      rw [← CommRingCat.comp_apply, ← Y.presheaf.map_comp]; rfl
    rw [this, ht0, map_zero]
  haveI := (isAffineOpen_top Y).isLocalization_basicOpen h
  obtain ⟨⟨_, j, rfl⟩, hj⟩ :=
    (IsLocalization.map_eq_zero_iff (Submonoid.powers h) Γ(Y, Y.basicOpen h) t).1 ht1
  simp only at hj
  rw [ht] at hj
  refine ⟨g ^ j * b0, ?_, n + j, ?_⟩
  · rw [map_mul, map_mul, map_pow, map_pow, hg, ← hh]
    linear_combination hj
  · rw [map_mul, map_pow, hb0']
    ring

private lemma mem_basicOpen_iff_aux {X Y : Scheme.{u}} [IsAffine X] [IsAffine Y] (a pr : Y ⟶ X)
    (c0 : Γ(Y, ⊤)) (g : Γ(X, ⊤)) (hg : a.appTop g = pr.appTop g) (V : X.Opens)
    (hV : V = X.basicOpen g) (s : Γ(X, V)) :
    ((a.app V ≫ Y.presheaf.map (homOfLE (inf_le_left :
        a ⁻¹ᵁ V ⊓ pr ⁻¹ᵁ V ≤ a ⁻¹ᵁ V)).op) s =
      Y.presheaf.map (homOfLE (le_top : a ⁻¹ᵁ V ⊓ pr ⁻¹ᵁ V ≤ ⊤)).op c0 *
        (pr.app V ≫ Y.presheaf.map (homOfLE (inf_le_right :
          a ⁻¹ᵁ V ⊓ pr ⁻¹ᵁ V ≤ pr ⁻¹ᵁ V)).op) s) ↔
    ∃ b : Γ(X, ⊤), a.appTop b = c0 * pr.appTop b ∧ ∃ n : ℕ,
      X.presheaf.map (homOfLE (le_top : V ≤ ⊤)).op b =
        s * X.presheaf.map (homOfLE (le_top : V ≤ ⊤)).op g ^ n := by
  subst hV
  obtain ⟨h, hh⟩ : ∃ h : Γ(Y, ⊤), h = pr.appTop g := ⟨_, rfl⟩
  have hOa : a ⁻¹ᵁ X.basicOpen g = Y.basicOpen h := by
    rw [Scheme.preimage_basicOpen_top, hg, hh]
  have hOp : pr ⁻¹ᵁ X.basicOpen g = Y.basicOpen h := by
    rw [Scheme.preimage_basicOpen_top, hh]
  set O : Y.Opens := a ⁻¹ᵁ X.basicOpen g ⊓ pr ⁻¹ᵁ X.basicOpen g with hO
  have hO1 : O ≤ Y.basicOpen h := inf_le_left.trans hOa.le
  have hO2 : Y.basicOpen h ≤ O := le_inf hOa.ge hOp.ge
  have hga := res_app_nat a (X.basicOpen g) O inf_le_left g
  have hgp := res_app_nat pr (X.basicOpen g) O inf_le_right g
  rw [hg, ← hh] at hga
  rw [← hh] at hgp
  have hunit := isUnit_restrict_of_le_basicOpen h O hO1
  constructor
  · exact fun E => exists_of_restrict_eq a pr c0 g hg h hh O inf_le_left inf_le_right hO2 s E
  · rintro ⟨b, hb, n, hbn⟩
    have hb1 := res_app_nat a (X.basicOpen g) O inf_le_left b
    have hb2 := res_app_nat pr (X.basicOpen g) O inf_le_right b
    have e1 : (a.app (X.basicOpen g) ≫
        Y.presheaf.map (homOfLE (inf_le_left : O ≤ a ⁻¹ᵁ X.basicOpen g)).op) s *
        (Y.presheaf.map (homOfLE (le_top : O ≤ ⊤)).op h) ^ n =
        Y.presheaf.map (homOfLE (le_top : O ≤ ⊤)).op (a.appTop b) := by
      rw [← hb1, hbn, ← hga]
      simp only [map_mul, map_pow]
    have e2 : Y.presheaf.map (homOfLE (le_top : O ≤ ⊤)).op c0 *
        (pr.app (X.basicOpen g) ≫
          Y.presheaf.map (homOfLE (inf_le_right : O ≤ pr ⁻¹ᵁ X.basicOpen g)).op) s *
        (Y.presheaf.map (homOfLE (le_top : O ≤ ⊤)).op h) ^ n =
        Y.presheaf.map (homOfLE (le_top : O ≤ ⊤)).op c0 *
          Y.presheaf.map (homOfLE (le_top : O ≤ ⊤)).op (pr.appTop b) := by
      rw [← hb2, hbn, ← hgp]
      simp only [map_mul, map_pow]
      ring
    refine sub_eq_zero.1 (((hunit.pow n).mul_left_eq_zero).1 ?_)
    rw [sub_mul, e1, e2, hb, map_mul, sub_self]

end Aux

/-- **Degrees on an invariant basic open.** Let `Spec k[M]` act on an affine `k`-scheme
`X = Spec A` and let `g ∈ A_0` be invariant. Then a section `s ∈ Γ(X, D(g)) = A_g` is homogeneous
of degree `λ` if and only if `s = a / gⁿ` for some `a ∈ A_λ` and some `n ≥ 0`, i.e.
`a|_{D(g)} = s · gⁿ`. -/
@[mmp "lem_tzn1_qt_slice_pullback_localized_degrees"]
public theorem mem_homogeneousSections_basicOpen_iff {k : Type u} [Field k]
    {M : Type u} [AddCommMonoid M] (X : Over (Spec (.of k))) [IsAffine X.left]
    [ModObj ((Spec (.of (AddMonoidAlgebra k M))).asOver (Spec (.of k))) X]
    {g : Γ(X.left, ⊤)} (hg : g ∈ homogeneousSections (0 : M) X ⊤)
    (lam : M) (s : Γ(X.left, X.left.basicOpen g)) :
    s ∈ homogeneousSections lam X (X.left.basicOpen g) ↔
      ∃ a ∈ homogeneousSections lam X ⊤, ∃ n : ℕ,
        X.left.presheaf.map (homOfLE le_top : X.left.basicOpen g ⟶ ⊤).op a =
          s * X.left.presheaf.map (homOfLE le_top : X.left.basicOpen g ⟶ ⊤).op g ^ n := by
  have hG : IsAffine (((Spec (.of (AddMonoidAlgebra k M))).asOver (Spec (.of k))) ⊗ X).left := by
    haveI : IsAffineHom ((Spec (.of (AddMonoidAlgebra k M))).asOver (Spec (.of k))).hom :=
      inferInstanceAs
        (IsAffineHom (Spec.map (CommRingCat.ofHom (algebraMap k (AddMonoidAlgebra k M)))))
    haveI : IsAffineHom (snd ((Spec (.of (AddMonoidAlgebra k M))).asOver (Spec (.of k))) X).left := by
      rw [Over.snd_left]
      exact MorphismProperty.of_isPullback (P := @IsAffineHom)
        (IsPullback.of_hasPullback ((Spec (.of (AddMonoidAlgebra k M))).asOver (Spec (.of k))).hom
          X.hom) inferInstance
    exact isAffine_of_isAffineHom
      (snd ((Spec (.of (AddMonoidAlgebra k M))).asOver (Spec (.of k))) X).left
  have hg0 := (top_iff _ _ _ g).1 hg
  have hone : (Scheme.ΓSpecIso (.of (AddMonoidAlgebra k M))).inv (AddMonoidAlgebra.of' k M 0) =
      1 := by
    have : AddMonoidAlgebra.of' k M 0 = 1 := rfl
    rw [this, map_one]
  have hc0 : (fst ((Spec (.of (AddMonoidAlgebra k M))).asOver (Spec (.of k))) X).left.appTop
      ((Scheme.ΓSpecIso (.of (AddMonoidAlgebra k M))).inv (AddMonoidAlgebra.of' k M 0)) = 1 := by
    rw [hone]
    exact map_one _
  rw [hc0, one_mul] at hg0
  refine Iff.trans Iff.rfl (Iff.trans
    (mem_basicOpen_iff_aux
      (ModObj.smul (M := (Spec (.of (AddMonoidAlgebra k M))).asOver (Spec (.of k)))
        (X := X)).left
      (snd ((Spec (.of (AddMonoidAlgebra k M))).asOver (Spec (.of k))) X).left
      ((fst ((Spec (.of (AddMonoidAlgebra k M))).asOver (Spec (.of k))) X).left.appTop
        ((Scheme.ΓSpecIso (.of (AddMonoidAlgebra k M))).inv (AddMonoidAlgebra.of' k M lam)))
      g hg0 _ rfl s) ?_)
  exact ⟨fun ⟨b, hb, n, hn⟩ => ⟨b, (top_iff _ _ _ b).2 hb, n, hn⟩,
    fun ⟨b, hb, n, hn⟩ => ⟨b, (top_iff _ _ _ b).1 hb, n, hn⟩⟩

end MMP
