module
public import Mathlib.AlgebraicGeometry.Morphisms.Affine
public import Mathlib.AlgebraicGeometry.Morphisms.FiniteType
public import Mathlib.Combinatorics.Quiver.ReflQuiver
public import Mathlib.Order.CompletePartialOrder
public import MMP.Attr

/-!
# A locally finitely generated quasi-coherent algebra on an affine scheme

Let `S` be an affine scheme and `𝒜` a quasi-coherent `𝒪_S`-algebra such that `S` is covered by
affine opens `Vᵢ` with every `𝒜(Vᵢ)` a finitely generated `𝒪_S(Vᵢ)`-algebra. Then `𝒜(S)` is a
finitely generated `Γ(S, 𝒪_S)`-algebra. This is the statement that being of finite type is local
on the target, applied to the relative spectrum `Spec_S 𝒜 → S`, which is affine over `S` with
ring of global sections `𝒜(S)`.

## Main results

* `AlgebraicGeometry.Scheme.Hom.finiteType_appTop_of_iSup_eq_top`: for an affine morphism
  `f : X ⟶ S` to an affine scheme, if `Γ(S, Vᵢ) → Γ(X, f⁻¹ Vᵢ)` is of finite type for an affine
  open cover `Vᵢ` of `S`, then `Γ(S, ⊤) → Γ(X, ⊤)` is of finite type.

## Implementation notes

A quasi-coherent `𝒪_S`-algebra `𝒜` is encoded by its relative spectrum, an affine morphism
`f : X ⟶ S` (`AlgebraicGeometry.IsAffineHom`), with `𝒜(V) = Γ(X, f⁻¹ V)` and the
`𝒪_S(V)`-algebra structure given by `f.app V`; affine morphisms over `S` are anti-equivalent to
quasi-coherent `𝒪_S`-algebras. The source assumes `S` Noetherian; this is not needed, since being
of finite type is local on the target for every scheme. The affine base `S = Spec A` is encoded as
`[IsAffine S]`, with `A = Γ(S, ⊤)`.

## References

* [The Stacks Project, Tag 01T2][stacks-project]
-/

open CategoryTheory

universe u

namespace AlgebraicGeometry.Scheme.Hom

/-- **Finite generation of global sections of a locally finitely generated quasi-coherent
algebra on an affine scheme.** Let `f : X ⟶ S` be an affine morphism to an affine scheme (the
relative spectrum of a quasi-coherent `𝒪_S`-algebra `𝒜`, with `𝒜(V) = Γ(X, f⁻¹ V)`). If `S` is
covered by affine opens `Vᵢ` such that each `Γ(S, Vᵢ) → Γ(X, f⁻¹ Vᵢ)` is of finite type, then
`Γ(S, ⊤) → Γ(X, ⊤)` is of finite type. -/
@[mmp "lem_bmn_stacks_finite_type_affine"]
public theorem finiteType_appTop_of_iSup_eq_top {X S : Scheme.{u}} (f : X ⟶ S) [IsAffineHom f]
    [IsAffine S] {ι : Type*} (V : ι → S.affineOpens) (hV : ⨆ i, (V i : S.Opens) = ⊤)
    (hfg : ∀ i, (f.app (V i)).hom.FiniteType) : f.appTop.hom.FiniteType := by
  have : LocallyOfFiniteType f := by
    rw [HasRingHomProperty.iff_exists_appLE (P := @LocallyOfFiniteType)
      (RingHom.finiteType_stableUnderComposition.stableUnderCompositionWithLocalizationAway
        RingHom.finiteType_holdsForLocalizationAway).1]
    intro x
    have hx : f x ∈ (⨆ i, (V i : S.Opens)) := hV ▸ trivial
    obtain ⟨i, hi⟩ := TopologicalSpace.Opens.mem_iSup.mp hx
    refine ⟨V i, ⟨f ⁻¹ᵁ (V i : S.Opens), (V i).2.preimage f⟩, hi, le_rfl, ?_⟩
    simpa [Scheme.Hom.app_eq_appLE] using hfg i
  have : IsAffine X := isAffine_of_isAffineHom f
  exact HasRingHomProperty.appTop @LocallyOfFiniteType f ‹_›

end AlgebraicGeometry.Scheme.Hom
