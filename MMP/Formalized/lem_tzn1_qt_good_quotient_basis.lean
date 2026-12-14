module
public import MMP.Formalized.def_tzn1_qt_good_quotient

/-!
# Good quotients can be checked on a basis

Let `T = Spec k[M]` act on a `k`-scheme `X` and let `π : X → Y` be a `T`-invariant morphism,
`π ∘ act = π ∘ pr₂`. Suppose that `𝓑` is a basis of the topology of `Y` consisting of affine opens
`V` such that `π⁻¹ V` is affine and `𝒪_Y(V) → 𝒪_X(π⁻¹ V)` is an isomorphism onto the invariant
sections `𝒪_X(π⁻¹ V)_0`. Then `π` is a good quotient.

## Main results

* `isGoodQuotient_of_isBasis`: a `T`-invariant morphism which is a good quotient over the
  members of a basis of affine opens of `Y` is a good quotient.

## Implementation notes

* The basis is a set `𝓑` of opens of `Y` with `TopologicalSpace.Opens.IsBasis 𝓑`. That
  `𝒪_Y(V) → 𝒪_X(π⁻¹ V)` is an isomorphism onto `𝒪_X(π⁻¹ V)_0` is stated as: `π.app V` is
  injective and its range is `homogeneousSections 0 X (π ⁻¹ᵁ V)`.

## References

* [J. Włodarczyk, *Cobordant blow-ups*], arXiv:2203.03090
-/

@[expose] public section

open CategoryTheory MonoidalCategory CartesianMonoidalCategory AlgebraicGeometry Opposite

universe u

namespace MMP

private lemma res_res {X : Scheme.{u}} {U₁ U₂ U₃ : X.Opens} (h₁ : U₁ ≤ U₂) (h₂ : U₂ ≤ U₃)
    (s : Γ(X, U₃)) :
    X.presheaf.map (homOfLE h₁).op (X.presheaf.map (homOfLE h₂).op s) =
      X.presheaf.map (homOfLE (h₁.trans h₂)).op s := by
  rw [← CommRingCat.comp_apply, ← Functor.map_comp]
  rfl

private lemma app_res {X Y : Scheme.{u}} (π : X ⟶ Y) {V W : Y.Opens} (h : W ≤ V) (s : Γ(Y, V)) :
    π.app W (Y.presheaf.map (homOfLE h).op s) =
      X.presheaf.map (homOfLE (show π ⁻¹ᵁ W ≤ π ⁻¹ᵁ V from fun x hx => h hx)).op (π.app V s) :=
  ConcreteCategory.congr_hom (Scheme.Hom.naturality π (homOfLE h).op) s

private lemma injective_app_of_isBasis {X Y : Scheme.{u}} (π : X ⟶ Y) (𝓑 : Set Y.Opens)
    (h𝓑 : TopologicalSpace.Opens.IsBasis 𝓑) (hinj : ∀ V ∈ 𝓑, Function.Injective (π.app V))
    (V : Y.Opens) : Function.Injective (π.app V) := by
  intro s t hst
  let ι := {W : Y.Opens // W ∈ 𝓑 ∧ W ≤ V}
  refine TopCat.Sheaf.eq_of_locally_eq' Y.sheaf (fun i : ι => i.1) V (fun i => homOfLE i.2.2)
    ?_ s t ?_
  · intro x hx
    obtain ⟨W, hW, hxW, hWV⟩ := TopologicalSpace.Opens.isBasis_iff_nbhd.1 h𝓑 hx
    exact (le_iSup (fun i : ι => i.1) ⟨W, hW, hWV⟩) hxW
  · intro i
    exact hinj i.1 i.2.1
      ((app_res π i.2.2 s).trans ((congrArg _ hst).trans (app_res π i.2.2 t).symm))

private lemma mem_range_app_of_isBasis {X Y : Scheme.{u}} (π : X ⟶ Y) (𝓑 : Set Y.Opens)
    (h𝓑 : TopologicalSpace.Opens.IsBasis 𝓑) (hinj : ∀ V ∈ 𝓑, Function.Injective (π.app V))
    (V : Y.Opens) (s : Γ(X, π ⁻¹ᵁ V))
    (hs : ∀ W ∈ 𝓑, ∀ h : W ≤ V,
      X.presheaf.map (homOfLE (show π ⁻¹ᵁ W ≤ π ⁻¹ᵁ V from fun x hx => h hx)).op s ∈
        Set.range (π.app W)) :
    s ∈ Set.range (π.app V) := by
  let ι := {W : Y.Opens // W ∈ 𝓑 ∧ W ≤ V}
  choose t ht using fun i : ι => hs i.1 i.2.1 i.2.2
  have hcover : V ≤ iSup (fun i : ι => i.1) := by
    intro x hx
    obtain ⟨W, hW, hxW, hWV⟩ := TopologicalSpace.Opens.isBasis_iff_nbhd.1 h𝓑 hx
    exact (le_iSup (fun i : ι => i.1) ⟨W, hW, hWV⟩) hxW
  have hcompat : TopCat.Presheaf.IsCompatible Y.presheaf (fun i : ι => i.1) t := by
    intro i j
    apply injective_app_of_isBasis π 𝓑 h𝓑 hinj (i.1 ⊓ j.1)
    refine (app_res π (inf_le_left : i.1 ⊓ j.1 ≤ i.1) (t i)).trans (Eq.trans ?_
      (app_res π (inf_le_right : i.1 ⊓ j.1 ≤ j.1) (t j)).symm)
    rw [ht i, ht j, res_res, res_res]
  obtain ⟨g, hg, -⟩ := TopCat.Sheaf.existsUnique_gluing' Y.sheaf (fun i : ι => i.1) V
    (fun i => homOfLE i.2.2) hcover t hcompat
  refine ⟨g, ?_⟩
  refine TopCat.Sheaf.eq_of_locally_eq' X.sheaf (fun i : ι => π ⁻¹ᵁ i.1) (π ⁻¹ᵁ V)
    (fun i => homOfLE (fun x hx => i.2.2 hx)) ?_ _ _ ?_
  · intro x hx
    obtain ⟨W, hW, hxW, hWV⟩ := TopologicalSpace.Opens.isBasis_iff_nbhd.1 h𝓑
      (show π x ∈ V from hx)
    exact (le_iSup (fun i : ι => π ⁻¹ᵁ i.1) ⟨W, hW, hWV⟩) hxW
  · intro i
    exact (app_res π i.2.2 g).symm.trans ((congrArg (fun z => π.app i.1 z) (hg i)).trans (ht i))

private lemma res_eq_of_eq {X P : Scheme.{u}} (a pr : P ⟶ X) (c₀ : Γ(P, ⊤)) {V W : X.Opens}
    (h : W ≤ V) (s : Γ(X, V))
    (hs : P.presheaf.map (homOfLE (inf_le_left : a ⁻¹ᵁ V ⊓ pr ⁻¹ᵁ V ≤ a ⁻¹ᵁ V)).op (a.app V s) =
      P.presheaf.map (homOfLE (le_top : a ⁻¹ᵁ V ⊓ pr ⁻¹ᵁ V ≤ ⊤)).op c₀ *
        P.presheaf.map (homOfLE (inf_le_right : a ⁻¹ᵁ V ⊓ pr ⁻¹ᵁ V ≤ pr ⁻¹ᵁ V)).op
          (pr.app V s)) :
    P.presheaf.map (homOfLE (inf_le_left : a ⁻¹ᵁ W ⊓ pr ⁻¹ᵁ W ≤ a ⁻¹ᵁ W)).op
        (a.app W (X.presheaf.map (homOfLE h).op s)) =
      P.presheaf.map (homOfLE (le_top : a ⁻¹ᵁ W ⊓ pr ⁻¹ᵁ W ≤ ⊤)).op c₀ *
        P.presheaf.map (homOfLE (inf_le_right : a ⁻¹ᵁ W ⊓ pr ⁻¹ᵁ W ≤ pr ⁻¹ᵁ W)).op
          (pr.app W (X.presheaf.map (homOfLE h).op s)) := by
  have hj : a ⁻¹ᵁ W ⊓ pr ⁻¹ᵁ W ≤ a ⁻¹ᵁ V ⊓ pr ⁻¹ᵁ V :=
    inf_le_inf (fun x hx => h hx) (fun x hx => h hx)
  have := congrArg (fun z => P.presheaf.map (homOfLE hj).op z) hs
  simp only [map_mul, res_res] at this
  rw [app_res a h s, app_res pr h s, res_res, res_res]
  exact this

private lemma res_mem_homogeneousSections {k : Type u} [Field k] {M : Type u} [AddCommMonoid M]
    (χ : M) (X : Over (Spec (.of k)))
    [ModObj ((Spec (.of (AddMonoidAlgebra k M))).asOver (Spec (.of k))) X]
    {V W : X.left.Opens} (h : W ≤ V) {s : Γ(X.left, V)} (hs : s ∈ homogeneousSections χ X V) :
    X.left.presheaf.map (homOfLE h).op s ∈ homogeneousSections χ X W := by
  unfold homogeneousSections at hs ⊢
  change _ = _ at hs ⊢
  exact res_eq_of_eq _ _ _ h s hs

private lemma invariant_aux {X P Y : Scheme.{u}} (a pr : P ⟶ X) (π : X ⟶ Y) (hπ : a ≫ π = pr ≫ π)
    (V : Y.Opens) (t : Γ(Y, V)) (c₀ : Γ(P, ⊤)) (hc : c₀ = 1) :
    P.presheaf.map (homOfLE
        (inf_le_left : a ⁻¹ᵁ (π ⁻¹ᵁ V) ⊓ pr ⁻¹ᵁ (π ⁻¹ᵁ V) ≤ a ⁻¹ᵁ (π ⁻¹ᵁ V))).op
        (a.app (π ⁻¹ᵁ V) (π.app V t)) =
      P.presheaf.map (homOfLE
          (le_top : a ⁻¹ᵁ (π ⁻¹ᵁ V) ⊓ pr ⁻¹ᵁ (π ⁻¹ᵁ V) ≤ ⊤)).op c₀ *
        P.presheaf.map (homOfLE
          (inf_le_right : a ⁻¹ᵁ (π ⁻¹ᵁ V) ⊓ pr ⁻¹ᵁ (π ⁻¹ᵁ V) ≤ pr ⁻¹ᵁ (π ⁻¹ᵁ V))).op
          (pr.app (π ⁻¹ᵁ V) (π.app V t)) := by
  subst hc
  rw [map_one, one_mul]
  have e : a.app (π ⁻¹ᵁ V) (π.app V t) =
      P.presheaf.map (eqToHom (show a ⁻¹ᵁ (π ⁻¹ᵁ V) = pr ⁻¹ᵁ (π ⁻¹ᵁ V) from
        congrArg (fun f : P ⟶ Y => f ⁻¹ᵁ V) hπ)).op (pr.app (π ⁻¹ᵁ V) (π.app V t)) :=
    ConcreteCategory.congr_hom (Scheme.Hom.congr_app hπ V) t
  rw [e, ← CommRingCat.comp_apply, ← Functor.map_comp]
  rfl

private lemma mem_homogeneousSections_zero_of_comp_eq {k : Type u} [Field k] {M : Type u}
    [AddCommMonoid M] (X : Over (Spec (.of k)))
    [ModObj ((Spec (.of (AddMonoidAlgebra k M))).asOver (Spec (.of k))) X]
    {Y : Scheme.{u}} (π : X.left ⟶ Y)
    (hπ : (ModObj.smul (M := (Spec (.of (AddMonoidAlgebra k M))).asOver (Spec (.of k)))
        (X := X)).left ≫ π =
      (snd ((Spec (.of (AddMonoidAlgebra k M))).asOver (Spec (.of k))) X).left ≫ π)
    (V : Y.Opens) (t : Γ(Y, V)) :
    π.app V t ∈ homogeneousSections (0 : M) X (π ⁻¹ᵁ V) := by
  unfold homogeneousSections
  change _ = _
  refine invariant_aux _ _ π hπ V t _ ?_
  rw [AddMonoidAlgebra.of'_apply, ← AddMonoidAlgebra.one_def, map_one]
  exact map_one _

/-- Let `T = Spec k[M]` act on `X` and let `π : X → Y` satisfy `π ∘ act = π ∘ pr₂`. If `𝓑` is a
basis of the topology of `Y` consisting of affine opens `V` with `π⁻¹ V` affine and
`𝒪_Y(V) → 𝒪_X(π⁻¹ V)` an isomorphism onto `𝒪_X(π⁻¹ V)_0`, then `π` is a good quotient. -/
@[mmp "lem_tzn1_qt_good_quotient_basis"]
public theorem isGoodQuotient_of_isBasis {k : Type u} [Field k] (M : Type u) [AddCommMonoid M]
    {X : Over (Spec (.of k))}
    [ModObj ((Spec (.of (AddMonoidAlgebra k M))).asOver (Spec (.of k))) X]
    {Y : Scheme.{u}} (π : X.left ⟶ Y)
    (hπ : (ModObj.smul (M := (Spec (.of (AddMonoidAlgebra k M))).asOver (Spec (.of k)))
        (X := X)).left ≫ π =
      (snd ((Spec (.of (AddMonoidAlgebra k M))).asOver (Spec (.of k))) X).left ≫ π)
    (𝓑 : Set Y.Opens) (h𝓑 : TopologicalSpace.Opens.IsBasis 𝓑)
    (h𝓑_affine : ∀ V ∈ 𝓑, IsAffineOpen V)
    (h𝓑_preimage : ∀ V ∈ 𝓑, IsAffineOpen (π ⁻¹ᵁ V))
    (h𝓑_injective : ∀ V ∈ 𝓑, Function.Injective (π.app V))
    (h𝓑_range : ∀ V ∈ 𝓑,
      Set.range (π.app V) = (homogeneousSections (0 : M) X (π ⁻¹ᵁ V) : Set Γ(X.left, π ⁻¹ᵁ V))) :
    IsGoodQuotient M π := by
  refine ⟨?_, hπ, fun V _ => ⟨injective_app_of_isBasis π 𝓑 h𝓑 h𝓑_injective V, ?_⟩⟩
  · refine isAffineHom_of_forall_exists_isAffineOpen π fun y => ?_
    obtain ⟨W, hW, hyW, -⟩ := TopologicalSpace.Opens.isBasis_iff_nbhd.1 h𝓑
      (show y ∈ (⊤ : Y.Opens) from trivial)
    exact ⟨W, hyW, h𝓑_affine W hW, h𝓑_preimage W hW⟩
  · refine Set.Subset.antisymm ?_ ?_
    · rintro _ ⟨t, rfl⟩
      exact mem_homogeneousSections_zero_of_comp_eq X π hπ V t
    · intro s hs
      refine mem_range_app_of_isBasis π 𝓑 h𝓑 h𝓑_injective V s fun W hW hWV => ?_
      rw [h𝓑_range W hW]
      exact res_mem_homogeneousSections 0 X _ hs

end MMP

end
