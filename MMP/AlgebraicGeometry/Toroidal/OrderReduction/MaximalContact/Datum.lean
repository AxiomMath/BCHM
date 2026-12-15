module
public import MMP.AlgebraicGeometry.Toroidal.MarkedIdeal.MaximalContact

/-!
# Maximal contact data

Let `B` be a scheme over a field `k` (via `sB : B ⟶ Spec k`) with divisor `DB`, let `f : W ⟶ B`
be a log smooth `B`-scheme with boundary `DW`, and let `𝔞 = (ℐ, a)` be a marked ideal of maximal
order on `W` (`MarkedIdeal`, with `ℐ = 𝔞.I` and `a = 𝔞.m`) with `a ≥ 1`. A *maximal contact datum*
for `𝔞` is an open cover `(U α)` of `W`, indexed by an arbitrary (not necessarily finite) type,
together with, for each `α`, a maximal contact `H α ⊆ U α` for the restricted marked ideal
`(ℐ|_{U α}, a)` (`MarkedIdeal.IsMaximalContact`). The empty subscheme is allowed as `H α`; it is a
maximal contact exactly when the derivative ideal `𝒟^{(≤ a - 1)}_{W/B}(ℐ)|_{U α}`
(`logDerivativeIdeal`) is the unit ideal.

## Main definitions

* `MarkedIdeal.MaximalContactDatum`: maximal contact data for a marked ideal `𝔞` on a `B`-scheme
  `f : W ⟶ B` with boundary `DW`.

## Implementation notes

* The cover is indexed by an arbitrary type `ι : Type u` (coproducts over any such index exist in
  `Scheme.{u}`; on a non-quasi-compact `W` a finite datum need not exist), and its members are open
  subsets `U α : W.Opens` with `⨆ α, U α = ⊤`. Each `U α` carries the structure morphism
  `(U α).ι ≫ f` and the boundary `DW.comap (U α).ι`, and the restricted marked ideal is
  `⟨𝔞.I.comap (U α).ι, 𝔞.m⟩`.
* Each `H α` is given by its ideal sheaf on `U α`, as in `MarkedIdeal.IsMaximalContact`; the empty
  subscheme is the unit ideal `⊤`.
* In [ATW19, §2.9] and [ATW20, §7.3.3], a datum also comes with the disjoint union
  `p : ∐ α, U α → W`, the closed subscheme `∐ α, H α` of it, the homogenization of the pullback of
  `𝔞` along `p` (`MarkedIdeal.homogenization`), and the restriction to `∐ α, H α` of its
  coefficient ideal (`MarkedIdeal.coefficientIdeal`), marked with `a!`. These are determined by the
  fields `U` and `H` and are not recorded in the structure.
* The conditions that `𝔞` has maximal order, that `a ≥ 1` and that `f` is log smooth with respect
  to `DW` are not part of the definition.

## References

* [ATW19] D. Abramovich, M. Temkin, J. Włodarczyk, *Principalization of ideals on toroidal
  orbifolds*, arXiv:1709.03185, §2.9
* [ATW20] D. Abramovich, M. Temkin, J. Włodarczyk, *Relative desingularization and
  principalization of ideals*, arXiv:2003.03659, §7.3.3
-/

@[expose] public section

open CategoryTheory AlgebraicGeometry

universe u

namespace MMP

namespace MarkedIdeal

/-- A *maximal contact datum* for a marked ideal `𝔞 = (ℐ, a)` on a `B`-scheme `f : W ⟶ B` with
boundary `DW`: an open cover `(U α)` of `W`, indexed by an arbitrary type, together with, for
each `α`, a maximal contact `H α ⊆ U α` (given by its ideal sheaf) for the restricted marked ideal
`(ℐ|_{U α}, a)`. -/
@[mmp "def_tzn1_al_contact_datum"]
public structure MaximalContactDatum {k : Type u} [Field k] {B W : Scheme.{u}}
    (sB : B ⟶ Spec (.of k)) (DB : Mori.Divisor B) (f : W ⟶ B) (DW : W.IdealSheafData)
    (𝔞 : MarkedIdeal W) where
  /-- The index type of the cover. -/
  ι : Type u
  /-- The members `U α` of the open cover. -/
  U : ι → W.Opens
  /-- The `U α` cover `W`. -/
  iSup_eq_top : ⨆ α, U α = ⊤
  /-- The ideal sheaf of the maximal contact `H α ⊆ U α`. -/
  H : ∀ α, (U α).toScheme.IdealSheafData
  /-- `H α` is a maximal contact for `(ℐ|_{U α}, a)`. -/
  isMaximalContact : ∀ α,
    IsMaximalContact sB DB ((U α).ι ≫ f) (DW.comap (U α).ι)
      (⟨𝔞.I.comap (U α).ι, 𝔞.m⟩ : MarkedIdeal (U α).toScheme) (H α)

end MarkedIdeal

end MMP

end
