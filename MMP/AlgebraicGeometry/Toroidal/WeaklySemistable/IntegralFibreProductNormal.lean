module
public import Mathlib
public import MMP.Attr
public import MMP.AlgebraicGeometry.Divisor.PreimageDivisor
public import MMP.AlgebraicGeometry.Singularities.Snc.SncPair
public import MMP.AlgebraicGeometry.Toroidal.Defs
public import MMP.AlgebraicGeometry.Toroidal.WeaklySemistable.Defs
public import MMP.AlgebraicGeometry.Toroidal.WeaklySemistable.IntegralFibreProduct

/-!
# Integral fibre products of weakly semistable morphisms are normal

Let `(T, Σ_T)` be an snc pair and, for `a = 1, 2`, let `h_a : V_a → T` be a morphism from a
normal variety `V_a` which is toroidal with respect to `(h_a⁻¹(Supp Σ_T)_red, Σ_T)`, and whose
fibres over closed points `b ∈ T` are reduced and have all irreducible components of dimension
`dim V_a - dim T`. If `V₁ ×_T V₂` is integral, then it is a normal variety.

Each `h_a` is weakly semistable over `(T, Σ_T)` by `isWeaklySemistable_of_isToroidal`, and
`IsWeaklySemistable.connectedComponent_fibreProduct` shows that every connected component of the
fibre product of two weakly semistable morphisms is a normal variety.

## Main results

* `isNormalVariety_pullback_of_isToroidal`: an integral fibre product `V₁ ×_T V₂` of toroidal
  morphisms `h_a : V_a → T` with reduced equidimensional fibres is a normal variety.

## Implementation notes

* The base field is an algebraically closed field `k` of characteristic zero in place of `ℂ`,
  as for `isWeaklySemistable_pullback_of_isToroidal`.
* The fibre `h_a⁻¹(b)` is Mathlib's scheme-theoretic fibre `Scheme.Hom.fiber`. The dimension
  identity `dim C = dim V_a - dim T` is written `dim C + dim T = dim V_a`, which is equivalent as
  all three dimensions are finite.
* The hypothesis that `h_a` is surjective, made in [Abramovich–Karu], is not needed and is
  omitted.
* The structure morphism of `V₁ ×_T V₂` to `Spec k` is taken through the first factor; it equals
  the one through the second factor by `CategoryTheory.Limits.pullback.condition`.

## References

* [D. Abramovich, K. Karu, *Weak semistable reduction in characteristic 0*]
-/

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry

universe u

namespace MMP

open MMP.Mori

/-- Normal varieties are transported along an isomorphism of the source. -/
private lemma transport_normalVariety {k : Type u} [Field k] {Y Y' B : Scheme.{u}}
    {sB : B ⟶ Spec (.of k)} (g : Y ⟶ Y') [IsIso g] (h : Y' ⟶ B)
    (hv : IsNormalVariety k (h ≫ sB)) :
    IsNormalVariety k (g ≫ h ≫ sB) := by
  obtain ⟨hvar', hnorm'⟩ := hv
  haveI := hvar'.toLocallyOfFiniteType
  haveI := hvar'.toQuasiCompact
  haveI := hvar'.toIsSeparated
  haveI : IsIntegral Y' := hvar'.toIsIntegral
  haveI : Nonempty Y := ⟨(inv g).base (Nonempty.some inferInstance)⟩
  haveI : IsIntegral Y := isIntegral_of_isOpenImmersion g
  haveI := hnorm'
  have hvar : AlgebraicGeometry.IsVariety k (g ≫ h ≫ sB) :=
    (Mori.isVariety_iff k _).mpr ⟨inferInstance, inferInstance, inferInstance, inferInstance⟩
  haveI hnY : IsNormal Y := isNormal_of_etale g
  exact ⟨hvar, hnY⟩

/-- **Integral fibre products of weakly semistable morphisms are normal.** Let `(T, Σ_T)` be an
snc pair over an algebraically closed field of characteristic zero and, for `a = 1, 2`, let
`h_a : V_a ⟶ T` be a morphism from a normal variety, toroidal with respect to
`(h_a⁻¹(Supp Σ_T)_red, Σ_T)`, whose fibres over closed points are reduced with every irreducible
component of dimension `dim V_a - dim T`. If `V₁ ×_T V₂` is integral, then it is a normal
variety. -/
@[mmp "lem_tsr_ws_fibre_product_normal"]
public theorem isNormalVariety_pullback_of_isToroidal {k : Type u} [Field k] [IsAlgClosed k]
    [CharZero k] {V₁ V₂ T : Scheme.{u}} {sT : T ⟶ Spec (.of k)} {DT : Divisor T}
    (hT : IsSNCPair sT DT) {h₁ : V₁ ⟶ T} {h₂ : V₂ ⟶ T}
    (hV₁ : IsNormalVariety k (h₁ ≫ sT)) (hV₂ : IsNormalVariety k (h₂ ≫ sT))
    (ht₁ : IsToroidal sT DT h₁ (preimageDivisor h₁ DT.supp))
    (ht₂ : IsToroidal sT DT h₂ (preimageDivisor h₂ DT.supp))
    (hdim₁ : ∀ b ∈ closedPoints T, ∀ C ∈ irreducibleComponents (h₁.fiber b),
      topologicalKrullDim C + topologicalKrullDim T = topologicalKrullDim V₁)
    (hdim₂ : ∀ b ∈ closedPoints T, ∀ C ∈ irreducibleComponents (h₂.fiber b),
      topologicalKrullDim C + topologicalKrullDim T = topologicalKrullDim V₂)
    (hred₁ : ∀ b ∈ closedPoints T, IsReduced (h₁.fiber b))
    (hred₂ : ∀ b ∈ closedPoints T, IsReduced (h₂.fiber b))
    [IsIntegral (pullback h₁ h₂)] :
    IsNormalVariety k (pullback.fst h₁ h₂ ≫ h₁ ≫ sT) := by
  have hw₁ : IsWeaklySemistable sT DT h₁ :=
    isWeaklySemistable_of_isToroidal hT hV₁.1 ht₁ hdim₁ hred₁
  have hw₂ : IsWeaklySemistable sT DT h₂ :=
    isWeaklySemistable_of_isToroidal hT hV₂.1 ht₂ hdim₂ hred₂
  haveI : Nonempty (pullback h₁ h₂ : Scheme.{u}) := inferInstance
  obtain ⟨z⟩ := this
  have hZ : ∃ z : (pullback h₁ h₂ : Scheme.{u}),
      (((⊤ : (pullback h₁ h₂).Opens)) : Set (pullback h₁ h₂ : Scheme.{u})) =
        connectedComponent z := by
    refine ⟨z, ?_⟩
    rw [PreconnectedSpace.connectedComponent_eq_univ]
    rfl
  obtain ⟨hn, -⟩ := IsWeaklySemistable.connectedComponent_fibreProduct hT hV₁ hV₂ hw₁ hw₂ ⊤ hZ
  have := transport_normalVariety (sB := sT) (Scheme.topIso (pullback h₁ h₂)).inv
    (Scheme.Opens.ι (⊤ : (pullback h₁ h₂).Opens) ≫ pullback.fst h₁ h₂ ≫ h₁) (by simpa using hn)
  simpa using this

end MMP
