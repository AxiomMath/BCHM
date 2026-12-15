module
public import Mathlib
public import MMP.Attr
public import MMP.AlgebraicGeometry.DiagonalizableAction.HomogeneousSections
public import MMP.AlgebraicGeometry.DiagonalizableAction.ActionGrading

/-!
# Restricting a torus grading to a subgroup

Let a split torus `T` act on an affine scheme `Spec A` over a field `k`, and let `H ⊆ T` be a
finite subgroup, acting on `Spec A` by restriction. Restriction of characters is a group
homomorphism `r : X(T) → X(H)`, and the inclusion `H ⊆ T` is the morphism
`Spec k[X(H)] → Spec k[X(T)]` induced by the `k`-algebra map `k[X(T)] → k[X(H)]`, `χ ↦ r χ`.
For `λ ∈ X(H)`, the degree-`λ` part of `A` for the `H`-action is the internal direct sum
`A_λ = ⨁_{χ ∈ X(T), χ|_H = λ} A_χ` of the graded pieces `A_χ` for the `T`-action.

## Main results

* `homogeneousSections_eq_iSup_and_iSupIndep_of_smul_eq`: for a homomorphism `r : M → N` of
  commutative monoids, an action of `Spec k[M]` on `Spec A` and the action of `Spec k[N]` obtained
  by restricting it along `Spec k[N] → Spec k[M]`, the degree-`λ` piece of the restricted action
  is the supremum of the degree-`χ` pieces of the original action over `χ ∈ r⁻¹(λ)`, and these
  pieces are independent, so that the supremum is a direct sum.

## Implementation notes

* As for `homogeneousSections`, the torus is `Spec k[M]` and the finite subgroup is `Spec k[N]`,
  both viewed over `Spec k`, and actions are `CategoryTheory.ModObj` structures. The inclusion
  `H ⊆ T` is a morphism `ι : Spec k[N] ⟶ Spec k[M]` over `Spec k` whose underlying morphism of
  schemes is `Spec` of `AddMonoidAlgebra.mapDomainRingHom k r`, and "`H` acts by restriction" is
  the equation `act_H = (ι ▷ Spec A) ≫ act_T`.
* In [Wło22] one has `k = ℂ`, `M = X(T) = ℤⁿ`, `H` finite and `r` the (surjective)
  restriction of characters. The statement holds for any field `k`, any commutative monoids `M`,
  `N` and any homomorphism `r : M →+ N`; neither finiteness of `H` nor surjectivity of `r` is
  used.
* The direct sum `⨁_{r χ = λ} A_χ` is stated as the supremum of the pieces together with their
  independence (`iSupIndep`), which for additive subgroups of a commutative group says that the
  sum is direct.

## References

* [Wło22] J. Włodarczyk, *Cobordant blow-ups*, arXiv:2203.03090
-/

@[expose] public section

open CategoryTheory MonoidalCategory CartesianMonoidalCategory AlgebraicGeometry Opposite

universe u

namespace MMP

private theorem restr_top_injective' {P : Scheme.{u}} (U : P.Opens) (hU : U = ⊤) :
    Function.Injective (P.presheaf.map (homOfLE (le_top : U ≤ ⊤)).op) := by
  subst hU
  have : (homOfLE (le_top : (⊤ : P.Opens) ≤ ⊤)) = 𝟙 _ := rfl
  rw [this, op_id, P.presheaf.map_id]
  exact fun _ _ h => h

private theorem mem_aux' {P Y : Scheme.{u}} (a pr : P ⟶ Y) (c0 : Γ(P, ⊤)) (x : Γ(Y, ⊤)) :
    ((a.app ⊤ ≫ P.presheaf.map (homOfLE (inf_le_left : a ⁻¹ᵁ ⊤ ⊓ pr ⁻¹ᵁ ⊤ ≤ a ⁻¹ᵁ ⊤)).op) x =
      (P.presheaf.map (homOfLE (le_top : a ⁻¹ᵁ ⊤ ⊓ pr ⁻¹ᵁ ⊤ ≤ ⊤)).op c0) *
        (pr.app ⊤ ≫ P.presheaf.map
          (homOfLE (inf_le_right : a ⁻¹ᵁ ⊤ ⊓ pr ⁻¹ᵁ ⊤ ≤ pr ⁻¹ᵁ ⊤)).op) x) ↔
      a.appTop x = c0 * pr.appTop x := by
  have hO : a ⁻¹ᵁ ⊤ ⊓ pr ⁻¹ᵁ ⊤ = ⊤ := by simp
  have e1 : (a.app ⊤ ≫ P.presheaf.map
      (homOfLE (inf_le_left : a ⁻¹ᵁ ⊤ ⊓ pr ⁻¹ᵁ ⊤ ≤ a ⁻¹ᵁ ⊤)).op) x =
      P.presheaf.map (homOfLE (le_top : a ⁻¹ᵁ ⊤ ⊓ pr ⁻¹ᵁ ⊤ ≤ ⊤)).op (a.appTop x) := rfl
  have e2 : (pr.app ⊤ ≫ P.presheaf.map
      (homOfLE (inf_le_right : a ⁻¹ᵁ ⊤ ⊓ pr ⁻¹ᵁ ⊤ ≤ pr ⁻¹ᵁ ⊤)).op) x =
      P.presheaf.map (homOfLE (le_top : a ⁻¹ᵁ ⊤ ⊓ pr ⁻¹ᵁ ⊤ ≤ ⊤)).op (pr.appTop x) := rfl
  rw [e1, e2, ← map_mul, (restr_top_injective' _ hO).eq_iff]

private theorem mem_top_iff {k : Type u} [Field k] {M : Type u} [AddCommMonoid M] (χ : M)
    (A : Type u) [CommRing A] [Algebra k A]
    (act : ModObj ((Spec (.of (AddMonoidAlgebra k M))).asOver (Spec (.of k)))
      ((Spec (.of A)).asOver (Spec (.of k))))
    (x : Γ(((Spec (.of A)).asOver (Spec (.of k))).left, ⊤)) :
    x ∈ @homogeneousSections k _ M _ χ ((Spec (.of A)).asOver (Spec (.of k))) act ⊤ ↔
      (@ModObj.smul _ _ _ _ _ _ _ _ _ act).left.appTop x =
        (fst ((Spec (.of (AddMonoidAlgebra k M))).asOver (Spec (.of k)))
          ((Spec (.of A)).asOver (Spec (.of k)))).left.appTop
          ((Scheme.ΓSpecIso (.of (AddMonoidAlgebra k M))).inv (AddMonoidAlgebra.of' k M χ)) *
        (snd ((Spec (.of (AddMonoidAlgebra k M))).asOver (Spec (.of k)))
          ((Spec (.of A)).asOver (Spec (.of k)))).left.appTop x :=
  mem_aux' _ _ _ x

private theorem appTop_mapDomain {k : Type u} [Field k] {M N : Type u} [AddCommMonoid M]
    [AddCommMonoid N] (r : M →+ N) (χ : M) :
    (Spec.map (CommRingCat.ofHom (AddMonoidAlgebra.mapDomainRingHom k r))).appTop
      ((Scheme.ΓSpecIso (.of (AddMonoidAlgebra k M))).inv (AddMonoidAlgebra.of' k M χ)) =
      (Scheme.ΓSpecIso (.of (AddMonoidAlgebra k N))).inv (AddMonoidAlgebra.of' k N (r χ)) := by
  have := Scheme.ΓSpecIso_inv_naturality
    (CommRingCat.ofHom (AddMonoidAlgebra.mapDomainRingHom k r))
  have h := congr($(this) (AddMonoidAlgebra.of' k M χ))
  have h2 : AddMonoidAlgebra.mapDomainRingHom k r (AddMonoidAlgebra.of' k M χ) =
      AddMonoidAlgebra.of' k N (r χ) := by
    simp [AddMonoidAlgebra.of', AddMonoidAlgebra.mapDomainRingHom_apply]
  rw [← h2]
  exact h.symm

/-- If `𝒜` spans `G`, `ℬ` is independent and `𝒜 χ ≤ ℬ (r χ)` for all `χ`, then `ℬ μ` is
contained in the supremum of the `𝒜 χ` over `χ ∈ r⁻¹(μ)`. -/
private theorem le_iSup_preimage_of_le {G ι ι' : Type*} [AddCommGroup G] (r : ι → ι')
    (𝒜 : ι → AddSubgroup G) (ℬ : ι' → AddSubgroup G) (h𝒜 : ⨆ χ, 𝒜 χ = ⊤) (hℬ : iSupIndep ℬ)
    (hle : ∀ χ, 𝒜 χ ≤ ℬ (r χ)) (μ : ι') :
    ℬ μ ≤ ⨆ χ ∈ r ⁻¹' {μ}, 𝒜 χ := by
  intro a ha
  set S := ⨆ χ ∈ r ⁻¹' {μ}, 𝒜 χ with hS
  set S' := ⨆ χ ∈ {χ | r χ ≠ μ}, 𝒜 χ with hS'
  have htop : S ⊔ S' = ⊤ := by
    refine top_unique ?_
    rw [← h𝒜]
    refine iSup_le fun χ => ?_
    by_cases h : r χ = μ
    · exact le_trans (le_iSup₂ (f := fun χ (_ : χ ∈ r ⁻¹' {μ}) => 𝒜 χ) χ h) le_sup_left
    · exact le_trans (le_iSup₂ (f := fun χ (_ : χ ∈ {χ | r χ ≠ μ}) => 𝒜 χ) χ h) le_sup_right
  have hSle : S ≤ ℬ μ := by
    refine iSup₂_le fun χ hχ => ?_
    have : r χ = μ := hχ
    exact this ▸ hle χ
  have hS'le : S' ≤ ⨆ ν ∈ {ν | ν ≠ μ}, ℬ ν := by
    refine iSup₂_le fun χ hχ => ?_
    exact le_trans (hle χ) (le_iSup₂ (f := fun ν (_ : ν ∈ {ν | ν ≠ μ}) => ℬ ν) (r χ) hχ)
  have hdis : Disjoint (ℬ μ) (⨆ ν ∈ {ν | ν ≠ μ}, ℬ ν) := by
    have := hℬ μ
    simpa [iSup_subtype'] using this
  have ha' : a ∈ S ⊔ S' := by rw [htop]; trivial
  obtain ⟨s, hs, s', hs', rfl⟩ := AddSubgroup.mem_sup.1 ha'
  have h1 : s' ∈ ℬ μ := by
    have := (ℬ μ).sub_mem ha (hSle hs)
    simpa using this
  have h2 : s' = 0 := by
    have := hdis.le_bot ⟨h1, hS'le hs'⟩
    simpa using this
  rw [h2, add_zero]; exact hs

/-- The graded pieces of an action are contained in those of the restricted action. -/
private theorem homogeneousSections_le_restrict {k : Type u} [Field k]
    {M N : Type u} [AddCommMonoid M] [AddCommMonoid N] (r : M →+ N)
    (A : Type u) [CommRing A] [Algebra k A]
    (ι : (Spec (.of (AddMonoidAlgebra k N))).asOver (Spec (.of k)) ⟶
      (Spec (.of (AddMonoidAlgebra k M))).asOver (Spec (.of k)))
    (hι : ι.left = Spec.map (CommRingCat.ofHom (AddMonoidAlgebra.mapDomainRingHom k r)))
    (actT : ModObj ((Spec (.of (AddMonoidAlgebra k M))).asOver (Spec (.of k)))
      ((Spec (.of A)).asOver (Spec (.of k))))
    (actH : ModObj ((Spec (.of (AddMonoidAlgebra k N))).asOver (Spec (.of k)))
      ((Spec (.of A)).asOver (Spec (.of k))))
    (hact : actH.smul = ι ▷ (Spec (.of A)).asOver (Spec (.of k)) ≫ actT.smul) (χ : M) :
    @homogeneousSections k _ M _ χ ((Spec (.of A)).asOver (Spec (.of k))) actT ⊤ ≤
      @homogeneousSections k _ N _ (r χ) ((Spec (.of A)).asOver (Spec (.of k))) actH ⊤ := by
  intro x hx
  rw [mem_top_iff] at hx ⊢
  have f1 : actH.smul.left = (ι ▷ (Spec (.of A)).asOver (Spec (.of k))).left ≫ actT.smul.left := by
    rw [hact]; rfl
  have f2 : (snd ((Spec (.of (AddMonoidAlgebra k N))).asOver (Spec (.of k)))
      ((Spec (.of A)).asOver (Spec (.of k)))).left =
      (ι ▷ (Spec (.of A)).asOver (Spec (.of k))).left ≫
        (snd ((Spec (.of (AddMonoidAlgebra k M))).asOver (Spec (.of k)))
          ((Spec (.of A)).asOver (Spec (.of k)))).left := by
    rw [← Over.comp_left, whiskerRight_snd]
  have f3 : (fst ((Spec (.of (AddMonoidAlgebra k N))).asOver (Spec (.of k)))
      ((Spec (.of A)).asOver (Spec (.of k)))).left ≫ ι.left =
      (ι ▷ (Spec (.of A)).asOver (Spec (.of k))).left ≫
        (fst ((Spec (.of (AddMonoidAlgebra k M))).asOver (Spec (.of k)))
          ((Spec (.of A)).asOver (Spec (.of k)))).left := by
    rw [← Over.comp_left, ← Over.comp_left, whiskerRight_fst]
  have e : ι.left.appTop ((Scheme.ΓSpecIso (.of (AddMonoidAlgebra k M))).inv
      (AddMonoidAlgebra.of' k M χ)) =
      (Scheme.ΓSpecIso (.of (AddMonoidAlgebra k N))).inv (AddMonoidAlgebra.of' k N (r χ)) := by
    rw [hι]
    exact appTop_mapDomain r χ
  have key : (fst ((Spec (.of (AddMonoidAlgebra k N))).asOver (Spec (.of k)))
      ((Spec (.of A)).asOver (Spec (.of k)))).left.appTop
        ((Scheme.ΓSpecIso (.of (AddMonoidAlgebra k N))).inv (AddMonoidAlgebra.of' k N (r χ))) =
      (ι ▷ (Spec (.of A)).asOver (Spec (.of k))).left.appTop
        ((fst ((Spec (.of (AddMonoidAlgebra k M))).asOver (Spec (.of k)))
          ((Spec (.of A)).asOver (Spec (.of k)))).left.appTop
        ((Scheme.ΓSpecIso (.of (AddMonoidAlgebra k M))).inv (AddMonoidAlgebra.of' k M χ))) := by
    have := congr(ConcreteCategory.hom (Scheme.Hom.appTop $f3)
      ((Scheme.ΓSpecIso (.of (AddMonoidAlgebra k M))).inv (AddMonoidAlgebra.of' k M χ)))
    rw [Scheme.Hom.comp_appTop, Scheme.Hom.comp_appTop] at this
    rw [← e]
    exact this
  rw [f1, f2, Scheme.Hom.comp_appTop, Scheme.Hom.comp_appTop]
  show (ι ▷ (Spec (.of A)).asOver (Spec (.of k))).left.appTop (actT.smul.left.appTop x) = _ *
    (ι ▷ (Spec (.of A)).asOver (Spec (.of k))).left.appTop
      ((snd ((Spec (.of (AddMonoidAlgebra k M))).asOver (Spec (.of k)))
          ((Spec (.of A)).asOver (Spec (.of k)))).left.appTop x)
  rw [hx, map_mul, key]

/-- The graded pieces of an action, transported to `A`, are independent and span `A`. -/
private theorem iSup_eq_top_and_iSupIndep_map {k : Type u} [Field k] {M : Type u}
    [AddCommMonoid M] (A : Type u) [CommRing A] [Algebra k A]
    (act : ModObj ((Spec (.of (AddMonoidAlgebra k M))).asOver (Spec (.of k)))
      ((Spec (.of A)).asOver (Spec (.of k)))) :
    (⨆ χ, (@homogeneousSections k _ M _ χ ((Spec (.of A)).asOver (Spec (.of k))) act ⊤).map
        (Scheme.ΓSpecIso (.of A)).hom.hom.toAddMonoidHom) = ⊤ ∧
      iSupIndep fun χ ↦
        (@homogeneousSections k _ M _ χ ((Spec (.of A)).asOver (Spec (.of k))) act ⊤).map
        (Scheme.ΓSpecIso (.of A)).hom.hom.toAddMonoidHom := by
  classical
  have hT := homogeneousSections_injective_and_range_eq (k := k) (M := M) A
  have hm := Set.mem_range_self (f := fun (act : ModObj ((Spec (.of (AddMonoidAlgebra k M))).asOver
    (Spec (.of k))) ((Spec (.of A)).asOver (Spec (.of k)))) (χ : M) ↦
      (@homogeneousSections k _ M _ χ ((Spec (.of A)).asOver (Spec (.of k))) act ⊤).map
        (Scheme.ΓSpecIso (.of A)).hom.hom.toAddMonoidHom) act
  rw [hT.2] at hm
  obtain ⟨𝒜, h𝒜, hi, -⟩ := hm
  have hfun : (fun χ ↦ (𝒜 χ).toAddSubgroup) = fun χ ↦
      (@homogeneousSections k _ M _ χ ((Spec (.of A)).asOver (Spec (.of k))) act ⊤).map
        (Scheme.ΓSpecIso (.of A)).hom.hom.toAddMonoidHom := funext h𝒜
  have hi' : DirectSum.IsInternal (fun χ ↦ (𝒜 χ).toAddSubgroup) := hi
  rw [← hfun]
  refine ⟨?_, hi'.addSubgroup_iSupIndep⟩
  rw [eq_top_iff]
  rintro a -
  obtain ⟨f, rfl⟩ := hi'.2 a
  induction f using DirectSum.induction_on with
  | zero => exact zero_mem _
  | of i x =>
    rw [DirectSum.coeAddMonoidHom_of]
    exact (le_iSup (fun χ ↦ (𝒜 χ).toAddSubgroup) i) x.2
  | add x y hx hy =>
    rw [map_add]
    exact add_mem hx hy

/-- Let `Spec k[M]` act on `Spec A`, let `r : M →+ N` be a homomorphism of commutative monoids
(restriction of characters `X(T) → X(H)` for a subgroup `H ⊆ T`), and let `Spec k[N]` act on
`Spec A` by restricting the action along `ι : Spec k[N] ⟶ Spec k[M]`, the morphism induced by
`k[M] → k[N]`, `χ ↦ r χ`. Then for `λ ∈ N` the degree-`λ` part `A_λ` for the `Spec k[N]`-action is
the direct sum `⨁_{r χ = λ} A_χ` of the graded pieces for the `Spec k[M]`-action. -/
@[mmp "lem_tzn1_qt_restricted_grading"]
public theorem homogeneousSections_eq_iSup_and_iSupIndep_of_smul_eq {k : Type u} [Field k]
    {M N : Type u} [AddCommMonoid M] [AddCommMonoid N] (r : M →+ N)
    (A : Type u) [CommRing A] [Algebra k A]
    (ι : (Spec (.of (AddMonoidAlgebra k N))).asOver (Spec (.of k)) ⟶
      (Spec (.of (AddMonoidAlgebra k M))).asOver (Spec (.of k)))
    (hι : ι.left = Spec.map (CommRingCat.ofHom (AddMonoidAlgebra.mapDomainRingHom k r)))
    (actT : ModObj ((Spec (.of (AddMonoidAlgebra k M))).asOver (Spec (.of k)))
      ((Spec (.of A)).asOver (Spec (.of k))))
    (actH : ModObj ((Spec (.of (AddMonoidAlgebra k N))).asOver (Spec (.of k)))
      ((Spec (.of A)).asOver (Spec (.of k))))
    (hact : actH.smul = ι ▷ (Spec (.of A)).asOver (Spec (.of k)) ≫ actT.smul) (μ : N) :
    @homogeneousSections k _ N _ μ ((Spec (.of A)).asOver (Spec (.of k))) actH ⊤ =
        (⨆ χ ∈ r ⁻¹' {μ}, @homogeneousSections k _ M _ χ ((Spec (.of A)).asOver (Spec (.of k)))
          actT ⊤) ∧
      iSupIndep fun χ : r ⁻¹' {μ} ↦
        @homogeneousSections k _ M _ χ.1 ((Spec (.of A)).asOver (Spec (.of k))) actT ⊤ := by
  classical
  obtain ⟨hT1, hT2⟩ := iSup_eq_top_and_iSupIndep_map A actT
  obtain ⟨-, hH2⟩ := iSup_eq_top_and_iSupIndep_map A actH
  have hle := homogeneousSections_le_restrict r A ι hι actT actH hact
  let E : Γ(((Spec (.of A)).asOver (Spec (.of k))).left, ⊤) ≃+ A :=
    (Scheme.ΓSpecIso (.of A)).commRingCatIsoToRingEquiv.toAddEquiv
  have hE : (E : Γ(((Spec (.of A)).asOver (Spec (.of k))).left, ⊤) →+ A) =
      (Scheme.ΓSpecIso (.of A)).hom.hom.toAddMonoidHom := AddMonoidHom.ext fun _ => rfl
  rw [← hE] at hT1 hT2 hH2
  refine ⟨?_, ?_⟩
  · refine le_antisymm ?_ (iSup₂_le fun χ hχ => ?_)
    · refine (AddSubgroup.map_le_map_iff_of_injective
        (f := (E : Γ(((Spec (.of A)).asOver (Spec (.of k))).left, ⊤) →+ A))
        E.injective).1 ?_
      simp only [AddSubgroup.map_iSup]
      exact le_iSup_preimage_of_le r _ _ hT1 hH2 (fun χ => AddSubgroup.map_mono (hle χ)) μ
    · have : r χ = μ := hχ
      exact this ▸ hle χ
  · have := hT2.comp (Subtype.val_injective : Function.Injective
      (Subtype.val : r ⁻¹' {μ} → M))
    exact (iSupIndep_map_orderIso_iff E.mapAddSubgroup).1 this

end MMP

end
