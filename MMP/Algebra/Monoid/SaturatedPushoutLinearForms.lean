module
public import Mathlib
public import MMP.Attr
public import MMP.Formalized.def_tzn1_base_change_chart_saturated_pushout

/-!
# Linear forms on a saturated pushout

Let `θ : P → Q` and `ϑ : P → R` be homomorphisms of commutative monoids. Write `Aᵍᵖ` for the
group completion of a commutative monoid `A` and `fᵍᵖ` for the homomorphism of group completions
induced by `f`. Let `Γ` be the quotient of `Rᵍᵖ × Qᵍᵖ` by `{(ϑᵍᵖ v, -θᵍᵖ v) : v ∈ Pᵍᵖ}`, `Γ_t` its
torsion subgroup and `Γ_f = Γ / Γ_t`. The saturated pushout `saturatedPushout θ ϑ` is a submonoid
`Q'' ⊆ Γ_f` with homomorphisms `ι : Q → Q''`, sending `q` to the class of `(0, q)`, and
`θ'' : R → Q''`, sending `y` to the class of `(y, 0)`. The group completion of `Q''` is `Γ_f`:
the map `Q''ᵍᵖ → Γ_f` induced by the inclusion `Q'' ⊆ Γ_f` is bijective.

Let `M` be a torsion-free module over a semiring `S`, and write `Hom(G, M)` for the `S`-module
`G →+ M` of linear forms on an abelian group `G`. Restriction along `ιᵍᵖ`, sending a linear form
`ℓ''` to `ℓ'' ∘ ιᵍᵖ`, is an `S`-linear isomorphism
`Hom(Q''ᵍᵖ / θ''ᵍᵖ(Rᵍᵖ), M) ≃ Hom(Qᵍᵖ / θᵍᵖ(Pᵍᵖ), M)`.

## Main results

* `saturatedPushout_bijective_lift_and_exists_linearEquiv`: the homomorphism `Q''ᵍᵖ → Γ_f` induced
  by the inclusion `Q'' ⊆ Γ_f` is bijective, and for every torsion-free `S`-module `M`, restriction
  along `ιᵍᵖ` is an `S`-linear isomorphism `Hom(Q''ᵍᵖ / θ''ᵍᵖ(Rᵍᵖ), M) ≃ Hom(Qᵍᵖ / θᵍᵖ(Pᵍᵖ), M)`.

## Implementation notes

* `saturatedPushout_bijective_lift_and_exists_linearEquiv` holds for arbitrary commutative monoids
  `P`, `Q` and `R` and linear forms with values in any torsion-free `S`-module `M`; this covers the
  case `P = ℕ^r`, `R = ℕ^{r''}` and `S = M = ℂ`, and more generally `S = M = k` for a field `k` of
  characteristic zero.
* The map `ℓ'' ↦ ℓ'' ∘ ιᵍᵖ` is characterised by its values `ℓ''(ι q)` on the classes of the
  elements `q ∈ Q`, which generate `Qᵍᵖ`.

## References

* D. Abramovich, K. Karu, *Weak semistable reduction in characteristic 0*
-/

@[expose] public section

open Algebra

universe u

namespace MMP

private lemma gen_exists {M : Type*} [AddCommMonoid M] (x : GrothendieckAddGroup M) :
    ∃ a b : M, x = GrothendieckAddGroup.of a - GrothendieckAddGroup.of b := by
  obtain ⟨⟨a, s⟩, h⟩ := (AddLocalization.addMonoidOf (⊤ : AddSubmonoid M)).surj x
  refine ⟨a, s, ?_⟩
  rw [eq_sub_iff_add_eq]
  exact h

private lemma ghext {M N : Type*} [AddCommMonoid M] [AddCommGroup N]
    {f g : GrothendieckAddGroup M →+ N}
    (h : ∀ m, f (GrothendieckAddGroup.of m) = g (GrothendieckAddGroup.of m)) : f = g := by
  apply GrothendieckAddGroup.lift.symm.injective
  rw [GrothendieckAddGroup.lift_symm_apply, GrothendieckAddGroup.lift_symm_apply]
  ext m
  exact h m

private lemma lift_of_of {M N : Type*} [AddCommMonoid M] [AddCommMonoid N] (f : M →+ N) (a : M) :
    GrothendieckAddGroup.lift (GrothendieckAddGroup.of.comp f) (GrothendieckAddGroup.of a)
      = GrothendieckAddGroup.of (f a) :=
  congr($(GrothendieckAddGroup.lift.symm_apply_apply (GrothendieckAddGroup.of.comp f)) a)

set_option maxHeartbeats 800000 in
/-- **Linear forms on a saturated pushout.** Let `(Q'', θ'', ι)` be the saturated pushout of
`θ : P → Q` and `ϑ : P → R`, a submonoid of `Γ_f = Γ / Γ_t`. Then the map `Q''ᵍᵖ → Γ_f` induced by
the inclusion is bijective, and for every torsion-free `S`-module `M` there is an `S`-linear
isomorphism `Hom(Q''ᵍᵖ / θ''ᵍᵖ(Rᵍᵖ), M) ≃ Hom(Qᵍᵖ / θᵍᵖ(Pᵍᵖ), M)` given by
`ℓ'' ↦ ℓ'' ∘ ιᵍᵖ`. -/
@[mmp "lem_tzn1_base_change_derivations_forms"]
public theorem saturatedPushout_bijective_lift_and_exists_linearEquiv {P Q R : Type u}
    [AddCommMonoid P] [AddCommMonoid Q] [AddCommMonoid R] (θ : P →+ Q) (ϑ : P →+ R)
    {S M : Type*} [Semiring S] [AddCommGroup M] [Module S M] [IsAddTorsionFree M] :
    let c := saturatedPushout θ ϑ
    let Γ := (GrothendieckAddGroup R × GrothendieckAddGroup Q) ⧸
      ((GrothendieckAddGroup.lift (GrothendieckAddGroup.of.comp ϑ)).prod
        (-GrothendieckAddGroup.lift (GrothendieckAddGroup.of.comp θ))).range
    let j : c.pt →+ Γ ⧸ AddCommGroup.torsion Γ :=
      { toFun := fun x ↦ x.1, map_zero' := rfl, map_add' := fun _ _ ↦ rfl }
    let G := GrothendieckAddGroup Q ⧸
      (GrothendieckAddGroup.lift (GrothendieckAddGroup.of.comp θ)).range
    let G'' := GrothendieckAddGroup c.pt ⧸
      (GrothendieckAddGroup.lift (GrothendieckAddGroup.of.comp c.inr.hom)).range
    Function.Bijective (GrothendieckAddGroup.lift j) ∧
      ∃ e : (G'' →+ M) ≃ₗ[S] (G →+ M), ∀ (ℓ'' : G'' →+ M) (q : Q),
        e ℓ'' (QuotientAddGroup.mk (GrothendieckAddGroup.of q)) =
          ℓ'' (QuotientAddGroup.mk (GrothendieckAddGroup.of (c.inl.hom q))) := by
  intro c Γ j G G''
  let πK : GrothendieckAddGroup R × GrothendieckAddGroup Q →+ Γ ⧸ AddCommGroup.torsion Γ :=
    (QuotientAddGroup.mk' _).comp (QuotientAddGroup.mk' _)
  have hι : ∀ q : Q, (c.inl.hom q).1 = πK (0, GrothendieckAddGroup.of q) := by
    intro q
    have : (c.inl.hom q).1 = πK (GrothendieckAddGroup.of.prodMap GrothendieckAddGroup.of (0, q)) := by
      simp only [c, saturatedPushout]
      rfl
    exact this.trans (congrArg πK (Prod.ext (map_zero (GrothendieckAddGroup.of (M := R))) rfl))
  have hθ : ∀ y : R, (c.inr.hom y).1 = πK (GrothendieckAddGroup.of y, 0) := by
    intro y
    have : (c.inr.hom y).1 = πK (GrothendieckAddGroup.of.prodMap GrothendieckAddGroup.of (y, 0)) := by
      simp only [c, saturatedPushout]
      rfl
    exact this.trans (congrArg πK (Prod.ext rfl (map_zero (GrothendieckAddGroup.of (M := Q)))))
  have hrep : ∀ k : Γ ⧸ AddCommGroup.torsion Γ, ∃ (r₁ r₂ : R) (q₁ q₂ : Q),
      k = ((c.inr.hom r₁).1 + (c.inl.hom q₁).1) - ((c.inr.hom r₂).1 + (c.inl.hom q₂).1) := by
    intro k
    obtain ⟨g, rfl⟩ := QuotientAddGroup.mk_surjective k
    obtain ⟨⟨a₁, a₂⟩, rfl⟩ := QuotientAddGroup.mk_surjective g
    obtain ⟨r₁, r₂, rfl⟩ := gen_exists a₁
    obtain ⟨q₁, q₂, rfl⟩ := gen_exists a₂
    refine ⟨r₁, r₂, q₁, q₂, ?_⟩
    have e : ((GrothendieckAddGroup.of r₁ - GrothendieckAddGroup.of r₂,
          GrothendieckAddGroup.of q₁ - GrothendieckAddGroup.of q₂) :
          GrothendieckAddGroup R × GrothendieckAddGroup Q) =
        ((GrothendieckAddGroup.of r₁, 0) + (0, GrothendieckAddGroup.of q₁)) -
          ((GrothendieckAddGroup.of r₂, 0) + (0, GrothendieckAddGroup.of q₂)) :=
      Prod.ext (by simp) (by simp)
    rw [hι, hι, hθ, hθ, ← map_add πK, ← map_add πK, ← map_sub πK, ← e]
    rfl
  have hlj : ∀ x : c.pt, GrothendieckAddGroup.lift j (GrothendieckAddGroup.of x) = x.1 := fun x ↦
    congr($(GrothendieckAddGroup.lift.symm_apply_apply j) x)
  have hadd : ∀ x y : c.pt, (x + y).1 = x.1 + y.1 := fun x y ↦ map_add j x y
  have hbij : Function.Bijective (GrothendieckAddGroup.lift j) := by
    constructor
    · rw [← AddMonoidHom.ker_eq_bot_iff, AddSubgroup.eq_bot_iff_forall]
      intro z hz
      obtain ⟨a, b, rfl⟩ := gen_exists z
      rw [AddMonoidHom.mem_ker, map_sub, hlj, hlj, sub_eq_zero] at hz
      rw [Subtype.ext hz, sub_self]
    · intro k
      obtain ⟨r₁, r₂, q₁, q₂, rfl⟩ := hrep k
      refine ⟨GrothendieckAddGroup.of (c.inr.hom r₁ + c.inl.hom q₁) -
        GrothendieckAddGroup.of (c.inr.hom r₂ + c.inl.hom q₂), ?_⟩
      exact (map_sub (GrothendieckAddGroup.lift j) _ _).trans
        (congrArg₂ (· - ·) ((hlj _).trans (hadd _ _)) ((hlj _).trans (hadd _ _)))
  refine ⟨hbij, ?_⟩
  have hcond : ∀ a : P, c.inl.hom (θ a) = c.inr.hom (ϑ a) := fun a ↦
    DFunLike.congr_fun (congrArg AddCommMonCat.Hom.hom c.condition) a
  let ι' : GrothendieckAddGroup Q →+ GrothendieckAddGroup c.pt :=
    GrothendieckAddGroup.lift (GrothendieckAddGroup.of.comp c.inl.hom)
  have hιθ : ι'.comp (GrothendieckAddGroup.lift (GrothendieckAddGroup.of.comp θ)) =
      (GrothendieckAddGroup.lift (GrothendieckAddGroup.of.comp c.inr.hom)).comp
        (GrothendieckAddGroup.lift (GrothendieckAddGroup.of.comp ϑ)) := by
    refine ghext fun a ↦ ?_
    exact ((congrArg ι' (lift_of_of θ a)).trans ((lift_of_of c.inl.hom (θ a)).trans
      (congrArg GrothendieckAddGroup.of (hcond a)))).trans
      ((lift_of_of c.inr.hom (ϑ a)).symm.trans
        (congrArg (GrothendieckAddGroup.lift (GrothendieckAddGroup.of.comp c.inr.hom))
          (lift_of_of ϑ a).symm))
  let φ : G →+ G'' := QuotientAddGroup.map _ _ ι' (by
    rintro _ ⟨g, rfl⟩
    exact ⟨GrothendieckAddGroup.lift (GrothendieckAddGroup.of.comp ϑ) g,
      (DFunLike.congr_fun hιθ g).symm⟩)
  have hφ : ∀ b, φ (QuotientAddGroup.mk b) = QuotientAddGroup.mk (ι' b) := fun b ↦ rfl
  have hm0 : ∀ r : R, (QuotientAddGroup.mk (GrothendieckAddGroup.of (c.inr.hom r)) : G'') = 0 :=
    fun r ↦ (QuotientAddGroup.eq_zero_iff _).2 ⟨GrothendieckAddGroup.of r, lift_of_of _ r⟩
  have hmφ : ∀ q : Q, (QuotientAddGroup.mk (GrothendieckAddGroup.of (c.inl.hom q)) : G'') =
      φ (QuotientAddGroup.mk (GrothendieckAddGroup.of q)) := fun q ↦
    congrArg QuotientAddGroup.mk (lift_of_of c.inl.hom q).symm
  have hlz : ∀ (r₁ r₂ : R) (q₁ q₂ : Q),
      GrothendieckAddGroup.lift j (GrothendieckAddGroup.of (c.inr.hom r₁ + c.inl.hom q₁) -
        GrothendieckAddGroup.of (c.inr.hom r₂ + c.inl.hom q₂)) =
      ((c.inr.hom r₁).1 + (c.inl.hom q₁).1) - ((c.inr.hom r₂).1 + (c.inl.hom q₂).1) :=
    fun r₁ r₂ q₁ q₂ ↦ (map_sub (GrothendieckAddGroup.lift j) _ _).trans
      (congrArg₂ (· - ·) ((hlj _).trans (hadd _ _)) ((hlj _).trans (hadd _ _)))
  have hZ : ∀ z : GrothendieckAddGroup c.pt, ∃ (r₁ r₂ : R) (q₁ q₂ : Q),
      z = GrothendieckAddGroup.of (c.inr.hom r₁ + c.inl.hom q₁) -
        GrothendieckAddGroup.of (c.inr.hom r₂ + c.inl.hom q₂) := by
    intro z
    obtain ⟨r₁, r₂, q₁, q₂, h⟩ := hrep (GrothendieckAddGroup.lift j z)
    exact ⟨r₁, r₂, q₁, q₂, hbij.1 (h.trans (hlz r₁ r₂ q₁ q₂).symm)⟩
  have key : ∀ (ℓ : G'' →+ M) (r : R) (q : Q),
      ℓ (QuotientAddGroup.mk (GrothendieckAddGroup.of (c.inr.hom r + c.inl.hom q))) =
        ℓ (φ (QuotientAddGroup.mk (GrothendieckAddGroup.of q))) := by
    intro ℓ r q
    rw [map_add, QuotientAddGroup.mk_add, hm0, zero_add, hmφ]
  let res : (G'' →+ M) →ₗ[S] (G →+ M) :=
    { toFun := fun ℓ ↦ ℓ.comp φ
      map_add' := fun _ _ ↦ rfl
      map_smul' := fun s ℓ ↦ AddMonoidHom.smul_comp s ℓ φ }
  have hinj : Function.Injective res := by
    intro ℓ₁ ℓ₂ h
    have h' : ∀ x, ℓ₁ (φ x) = ℓ₂ (φ x) := fun x ↦ DFunLike.congr_fun h x
    refine AddMonoidHom.ext fun x ↦ ?_
    obtain ⟨z, rfl⟩ := QuotientAddGroup.mk_surjective x
    obtain ⟨r₁, r₂, q₁, q₂, rfl⟩ := hZ z
    have hsub : ∀ (ℓ : G'' →+ M) (x y : c.pt), ℓ (QuotientAddGroup.mk
        (GrothendieckAddGroup.of x - GrothendieckAddGroup.of y)) =
        ℓ (QuotientAddGroup.mk (GrothendieckAddGroup.of x)) -
          ℓ (QuotientAddGroup.mk (GrothendieckAddGroup.of y)) := fun ℓ x y ↦
      (congrArg ℓ (QuotientAddGroup.mk_sub _ _ _)).trans (map_sub ℓ _ _)
    exact (hsub ℓ₁ _ _).trans ((congrArg₂ (· - ·) ((key ℓ₁ r₁ q₁).trans ((h' _).trans
      (key ℓ₂ r₁ q₁).symm)) ((key ℓ₁ r₂ q₂).trans ((h' _).trans (key ℓ₂ r₂ q₂).symm))).trans
      (hsub ℓ₂ _ _).symm)
  have hsurj : Function.Surjective res := by
    intro ℓ
    let f0 : GrothendieckAddGroup R × GrothendieckAddGroup Q →+ M :=
      ℓ.comp ((QuotientAddGroup.mk' _).comp (AddMonoidHom.snd _ _))
    have h1 : ((GrothendieckAddGroup.lift (GrothendieckAddGroup.of.comp ϑ)).prod
        (-GrothendieckAddGroup.lift (GrothendieckAddGroup.of.comp θ))).range ≤ f0.ker := by
      rintro _ ⟨g, rfl⟩
      have h0 : (QuotientAddGroup.mk (-(GrothendieckAddGroup.lift
          (GrothendieckAddGroup.of.comp θ) g)) : G) = 0 :=
        (QuotientAddGroup.eq_zero_iff _).2 (AddSubgroup.neg_mem _ ⟨g, rfl⟩)
      exact (congrArg ℓ h0).trans (map_zero ℓ)
    let f1 : Γ →+ M := QuotientAddGroup.lift _ f0 h1
    have h2 : AddCommGroup.torsion Γ ≤ f1.ker := by
      intro g hg
      obtain ⟨n, hn, hng⟩ := isOfFinAddOrder_iff_nsmul_eq_zero.1 ((AddCommGroup.mem_torsion g).1 hg)
      refine IsAddTorsionFree.eq_of_nsmul_eq_nsmul_of_addCommute (n := n) hn.ne'
        (AddCommute.all _ _) ?_
      rw [← map_nsmul, hng, map_zero, smul_zero]
    let f2 : Γ ⧸ AddCommGroup.torsion Γ →+ M := QuotientAddGroup.lift _ f1 h2
    let ℓ0 : GrothendieckAddGroup c.pt →+ M := f2.comp (GrothendieckAddGroup.lift j)
    have hℓ0 : ∀ x : c.pt, ℓ0 (GrothendieckAddGroup.of x) = f2 x.1 := fun x ↦
      congrArg f2 (hlj x)
    have h3 : (GrothendieckAddGroup.lift (GrothendieckAddGroup.of.comp c.inr.hom)).range ≤
        ℓ0.ker := by
      rintro _ ⟨g, rfl⟩
      have hr : ℓ0.comp (GrothendieckAddGroup.lift (GrothendieckAddGroup.of.comp c.inr.hom)) =
          0 := by
        refine ghext fun r ↦ ?_
        refine (congrArg ℓ0 (lift_of_of c.inr.hom r)).trans ((hℓ0 _).trans ?_)
        refine (congrArg f2 (hθ r)).trans ?_
        exact (congrArg ℓ (QuotientAddGroup.mk_zero _)).trans (map_zero ℓ)
      exact DFunLike.congr_fun hr g
    let ℓ'' : G'' →+ M := QuotientAddGroup.lift _ ℓ0 h3
    refine ⟨ℓ'', ?_⟩
    refine QuotientAddGroup.addMonoidHom_ext _ (ghext fun q ↦ ?_)
    exact (congrArg ℓ'' (hmφ q).symm).trans ((hℓ0 _).trans (congrArg f2 (hι q)))
  refine ⟨LinearEquiv.ofBijective res ⟨hinj, hsurj⟩, fun ℓ'' q ↦ ?_⟩
  exact congrArg ℓ'' (hmφ q).symm

end MMP

end
