module
public import Mathlib.CategoryTheory.Abelian.Exact
public import MMP.Attr
public import StacksFrontier.Homology.DerivedIndexing.Basic

/-!
# Vanishing of a right derived functor along a finite left resolution

Let `G : C ⥤ D` be an additive functor between abelian categories, where `C` has injective
resolutions, and let
`0 ⟶ Fₗ ⟶ ⋯ ⟶ F₁ ⟶ F₀ ⟶ F ⟶ 0`
be an exact sequence in `C`. If `R^{j+i} G (Fᵢ) = 0` for `0 ≤ i ≤ ℓ`, then `R^j G (F) = 0`.
This is a diagram chase in the long exact sequences of `R^• G` attached to the short exact
sequences into which the resolution splits (dimension shifting).

The main case of interest is `G = f_*` for a morphism of schemes `f : X ⟶ Y`, acting on
`𝒪_X`-modules, so that `R^j G = R^j f_*`.

## Main results

* `CategoryTheory.Functor.isZero_rightDerived_obj_of_exact`: if `R^{j+i} G (Fᵢ) = 0` for all
  `0 ≤ i ≤ ℓ`, then `R^j G (F) = 0`.

## Implementation notes

The exact sequence `Fₗ ⟶ ⋯ ⟶ F₀ ⟶ F` is a term `S : ComposableArrows C (ℓ + 1)`, read from left
to right, so `S.obj (Fin.rev i.succ)` is `Fᵢ` for `i : Fin (ℓ + 1)` and `S.obj (Fin.last _)` is
`F`. The two outer zeros are expressed by `Mono` of the first arrow and `Epi` of the last one.
The statement is made for an arbitrary additive functor; the morphism of schemes enters only
through `G = Scheme.Modules.pushforward f`.

The proof is by induction on `ℓ`. The leftmost object `Fₗ` is replaced by the cokernel of
`F_{ℓ+1} ⟶ F_ℓ`, which has vanishing `R^{j+ℓ}` by the long exact sequence of `R^• G`.
-/

open CategoryTheory Limits ComposableArrows

namespace CategoryTheory.Functor

variable {C : Type*} {D : Type*} [Category C] [Category D] [Abelian C] [Abelian D]
  [HasInjectiveResolutions C]

private theorem enoughInjectives_of_hasInjectiveResolutions : EnoughInjectives C :=
  ⟨fun X => by
    obtain ⟨I⟩ := (HasInjectiveResolutions.out X : HasInjectiveResolution X).out
    exact ⟨⟨I.cocomplex.X 0, I.injective 0, I.ι.f 0, I.instMonoFNatι 0⟩⟩⟩

/-- In a short exact sequence, vanishing of `R^{p+1} G` at the first term and of `R^p G` at the
middle term gives vanishing of `R^p G` at the last term. -/
private theorem isZero_rightDerived_X₃_of_shortExact (G : C ⥤ D) [G.Additive]
    {T : ShortComplex C} (hT : T.ShortExact) (p : ℕ)
    (h₂ : IsZero ((G.rightDerived p).obj T.X₂))
    (h₁ : IsZero ((G.rightDerived (p + 1)).obj T.X₁)) :
    IsZero ((G.rightDerived p).obj T.X₃) := by
  haveI := enoughInjectives_of_hasInjectiveResolutions (C := C)
  letI := HasDerivedCategory.standard C
  letI := HasDerivedCategory.standard D
  have h := (Stacks.DerivedIndexing.rightDerivedDeltaFunctorOfEnoughInjectives G).exact_δ₁ hT p
  exact h.isZero_X₂ (h₂.eq_of_src _ _) (h₁.eq_of_tgt _ _)

/-- Replacing the first object of an exact sequence by the cokernel of its first arrow gives an
exact sequence. -/
private theorem exact_precomp_cokernel {ℓ : ℕ} (S : ComposableArrows C (ℓ + 1 + 1))
    (hS : S.Exact) (c : cokernel (S.map' 0 1) ⟶ S.obj ⟨2, by omega⟩)
    (hc : cokernel.π (S.map' 0 1) ≫ c = S.map' 1 2) :
    (S.δ₀.δ₀.precomp c).Exact := by
  rcases ℓ with _ | m
  · exact { zero := fun i hi => by omega, exact := fun i hi => by omega }
  · apply ComposableArrows.exact_of_δ₀
    · have h12 := hS.toIsComplex.zero 1
      have hg : S.map' 1 2 ≫ S.map' 2 3 = 0 := h12
      have hz : c ≫ S.map' 2 3 = 0 := by
        rw [← cancel_epi (cokernel.π (S.map' 0 1)), ← Category.assoc, hc, comp_zero]
        exact hg
      refine (exact₂_iff _ ((isComplex₂_iff _).2 hz)).2 ?_
      let φ : ShortComplex.mk (S.map' 1 2) (S.map' 2 3) hg ⟶ ShortComplex.mk c (S.map' 2 3) hz :=
        ShortComplex.homMk (cokernel.π (S.map' 0 1)) (𝟙 _) (𝟙 _) (by simpa using hc) (by simp)
      haveI : Epi φ.τ₁ := inferInstanceAs (Epi (cokernel.π (S.map' 0 1)))
      haveI : IsIso φ.τ₂ := inferInstanceAs (IsIso (𝟙 _))
      haveI : Mono φ.τ₃ := inferInstanceAs (Mono (𝟙 _))
      exact (ShortComplex.exact_iff_of_epi_of_isIso_of_mono φ).1 (hS.exact 1)
    · exact hS.δ₀.δ₀

private theorem epi_precomp_cokernel {ℓ : ℕ} (S : ComposableArrows C (ℓ + 1 + 1))
    (c : cokernel (S.map' 0 1) ⟶ S.obj ⟨2, by omega⟩)
    (hc : cokernel.π (S.map' 0 1) ≫ c = S.map' 1 2) [Epi (S.map' (ℓ + 1) (ℓ + 1 + 1))] :
    Epi ((S.δ₀.δ₀.precomp c).map' ℓ (ℓ + 1)) := by
  rcases ℓ with _ | m
  · have : Epi (S.map' 1 2) := by assumption
    have hepi : Epi c := epi_of_epi_fac hc
    exact hepi
  · assumption

/-- Let `0 ⟶ Fₗ ⟶ ⋯ ⟶ F₀ ⟶ F ⟶ 0` be exact, encoded as `S : ComposableArrows C (ℓ + 1)` with
`S.obj (Fin.rev i.succ) = Fᵢ` and `S.obj (Fin.last _) = F`, and let `j` be such that
`R^{j+i} G (Fᵢ) = 0` for `0 ≤ i ≤ ℓ`. Then `R^j G (F) = 0`. For `G = f_*` this is the vanishing
of `R^j f_* F`. -/
@[mmp "lem_wpos_chase_vanishing"]
public theorem isZero_rightDerived_obj_of_exact (G : C ⥤ D) [G.Additive] {ℓ : ℕ}
    (S : ComposableArrows C (ℓ + 1)) (hS : S.Exact) [Mono (S.map' 0 1)]
    [Epi (S.map' ℓ (ℓ + 1))] (j : ℕ)
    (h : ∀ i : Fin (ℓ + 1), IsZero ((G.rightDerived (j + i)).obj (S.obj (Fin.rev i.succ)))) :
    IsZero ((G.rightDerived j).obj (S.obj (Fin.last (ℓ + 1)))) := by
  induction ℓ generalizing j with
  | zero =>
    haveI : IsIso (S.map' 0 1) := isIso_of_mono_of_epi _
    exact (h 0).of_iso (asIso ((G.rightDerived j).map (S.map' 0 1))).symm
  | succ ℓ ih =>
    let f := S.map' 0 1
    let g := S.map' 1 2
    have hfg : f ≫ g = 0 := hS.toIsComplex.zero 0
    let c : cokernel f ⟶ S.obj ⟨2, by omega⟩ := cokernel.desc f g hfg
    have hc : cokernel.π f ≫ c = g := cokernel.π_desc _ _ _
    let S' := ComposableArrows.precomp S.δ₀.δ₀ c
    have hT : (ShortComplex.mk f (cokernel.π f) (cokernel.condition f)).ShortExact :=
      ShortComplex.ShortExact.mk' (ShortComplex.exact_cokernel f) inferInstance inferInstance
    have hQ : IsZero ((G.rightDerived (j + ℓ)).obj (cokernel f)) := by
      refine isZero_rightDerived_X₃_of_shortExact G hT (j + ℓ) ?_ ?_
      · have e : Fin.rev (Fin.succ (⟨ℓ, by omega⟩ : Fin (ℓ + 1 + 1))) = ⟨1, by omega⟩ := by
          ext; simp [Fin.val_rev]
        have := h ⟨ℓ, by omega⟩
        rwa [e] at this
      · have e : Fin.rev (Fin.succ (⟨ℓ + 1, by omega⟩ : Fin (ℓ + 1 + 1))) = ⟨0, by omega⟩ := by
          ext; simp [Fin.val_rev]
        have := h ⟨ℓ + 1, by omega⟩
        rwa [e] at this
    have hc' : Mono c := (hS.exact 0).mono_cokernelDesc
    have hS' : S'.Exact := exact_precomp_cokernel S hS c hc
    haveI : Mono (S'.map' 0 1) := hc'
    haveI : Epi (S'.map' ℓ (ℓ + 1)) := epi_precomp_cokernel S c hc
    refine ih S' hS' j ?_
    intro i
    by_cases hi : (i : ℕ) = ℓ
    · have e : Fin.rev i.succ = (0 : Fin (ℓ + 1 + 1)) := by
        ext; simp [Fin.val_rev, hi]
      rw [e, hi]
      exact hQ
    · have e1 : Fin.rev i.succ = Fin.succ (⟨ℓ - 1 - i, by omega⟩ : Fin (ℓ + 1)) := by
        ext; simp [Fin.val_rev]; omega
      have e2 : Fin.rev i.castSucc.succ =
          Fin.succ (Fin.succ (⟨ℓ - 1 - i, by omega⟩ : Fin (ℓ + 1))) := by
        ext; simp [Fin.val_rev]; omega
      have := h i.castSucc
      rw [e2] at this
      rwa [e1]

end CategoryTheory.Functor
