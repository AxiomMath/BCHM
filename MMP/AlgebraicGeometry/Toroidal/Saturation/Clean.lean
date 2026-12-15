module
public import Mathlib
public import MMP.Attr
public import MMP.AlgebraicGeometry.Toroidal.Saturation.DifferentialSaturation

/-!
# Clean ideal sheaves

Let `(W, D_W, f)` be a log smooth `B`-scheme. An ideal sheaf `ℐ ⊆ 𝒪_W` is *clean* if its
differential saturation is the unit ideal: `𝒟^∞_{W/B}(ℐ) = 𝒪_W` (`logDifferentialSaturation`).
More generally, for a family `𝓕` of local logarithmic derivations, `ℐ` is `𝓕`-clean if
`𝓕^∞(ℐ) = 𝒪_W`.

## Main definitions

* `IsClean`: an ideal sheaf is `𝓕`-clean for a family `𝓕` of local logarithmic derivations; with
  the default family, it is clean.

## Implementation notes

* The unit ideal `𝒪_W` is the top element `⊤` of the complete lattice `W.IdealSheafData`.
* Abramovich, Temkin and Włodarczyk define cleanness for coherent ideals on log smooth `B`-schemes
  only. Like `logDifferentialSaturation`, `IsClean` is stated for any ideal sheaf `ℐ`, any
  morphism `f` and any ideal sheaf `D_W`, without coherence or log smoothness hypotheses.

## References

* [D. Abramovich, M. Temkin, J. Włodarczyk, *Relative desingularization and principalization of
  ideals*, arXiv:2003.03659]
-/

open CategoryTheory AlgebraicGeometry

universe u

namespace MMP

/-- An ideal sheaf `ℐ` on a `B`-scheme `W` with boundary ideal `D_W` is *`𝓕`-clean* if its
saturation is the unit ideal, `𝓕^∞(ℐ) = 𝒪_W`. With the default family `𝓕`, this says that `ℐ`
is *clean*: `𝒟^∞_{W/B}(ℐ) = 𝒪_W`. -/
@[expose, mmp "def_tzn1_or_clean"]
public def IsClean {W B : Scheme.{u}} (f : W ⟶ B)
    (DW : W.IdealSheafData) (I : W.IdealSheafData)
    (F : ∀ W₀ : W.Opens,
      Set ((PresheafOfModulesOfCommRing.unit W₀.toScheme.presheaf).Derivation (W₀.ι ≫ f).c) :=
      fun _ ↦ Set.univ) : Prop :=
  logDifferentialSaturation f DW I F = ⊤

end MMP
