module

public import MMP.AlgebraicGeometry.Positivity.RelativeBigDecomposition
public import MMP.AlgebraicGeometry.SpreadingOut.CanonicalDivisor

/-!
# Restricting to an open subset of the base

Let `π : X ⟶ U` be a morphism of schemes and `V ⊆ U` an open subset. This file collects the facts
which say that the data entering relative bigness over `U` — dominance of `π`, the dimension of
the source, the dimension of the base and the generic ranks of the sheaves `π_* 𝒪_X(⌊mD⌋)` — are
unchanged when `π` is replaced by its restriction `π ∣_ V : π⁻¹(V) ⟶ V`, provided `π⁻¹(V)` is
nonempty.

* Dominance is local on the target, so `π ∣_ V` is dominant whenever `π` is.
* A nonempty open subscheme of an integral scheme locally of finite type over a field has the
  same function field, hence, the dimension being the transcendence degree of the function field,
  the same dimension.
* A scheme of finite Krull dimension `b` has a nonempty affine open subset of dimension `b`: an
  affine open containing the smallest member of a chain of irreducible closed subsets of length
  `b` meets every member of the chain.
* Restriction of divisors to an open commutes with scaling and rounding down, and the divisorial
  sheaf of `D|_{π⁻¹(V)}` is the restriction of `𝒪_X(D)`, so the generic ranks of the
  push-forwards along `π ∣_ V` and along `π` agree.

## Main results

* `AlgebraicGeometry.IsDominant.morphismRestrict`: the restriction of a dominant morphism over an
  open of the target is dominant.
* `AlgebraicGeometry.Scheme.Opens.topologicalKrullDim_eq_of_locallyOfFiniteType`: a nonempty open
  subscheme of an integral scheme locally of finite type over a field has the same dimension.
* `AlgebraicGeometry.Scheme.exists_isAffineOpen_topologicalKrullDim_eq`: a scheme of finite
  dimension `b` has a nonempty affine open of dimension `b`.
* `MMP.Mori.DivisorWithCoeffs.roundDown_restrictOpen`: `⌊D|_W⌋ = ⌊D⌋|_W`.
* `MMP.Mori.relativeGenericRank_morphismRestrict_divisorialSheaf`: the generic rank of
  `(π ∣_ V)_* 𝒪(D|_{π⁻¹(V)})` is that of `π_* 𝒪_X(D)`.
-/

public section

universe u

open CategoryTheory AlgebraicGeometry

namespace AlgebraicGeometry

/-- The restriction `f ∣_ V` of a dominant morphism over an open `V` of the target is dominant:
dominance is local on the target. -/
instance IsDominant.morphismRestrict {X Y : Scheme.{u}} (f : X ⟶ Y) [IsDominant f]
    (V : Y.Opens) : IsDominant (f ∣_ V) :=
  IsZariskiLocalAtTarget.restrict ‹_› V

/-- A nonempty open subscheme `W` of an integral scheme `Y` locally of finite type over a field
`k` has the dimension of `Y`: both are the transcendence degree over `k` of the common function
field. -/
theorem Scheme.Opens.topologicalKrullDim_eq_of_locallyOfFiniteType {k : Type u} [Field k]
    {Y : Scheme.{u}} [IsIntegral Y] (sY : Y ⟶ Spec (.of k)) [LocallyOfFiniteType sY]
    (W : Y.Opens) [Nonempty W] : topologicalKrullDim W = topologicalKrullDim Y := by
  have : IsDominant W.ι := Opens.isDominant_ι (W.isOpen.dense ⟨_, (Classical.arbitrary W).2⟩)
  have hbij := MMP.Mori.functionFieldMap_bijective_of_isOpenImmersion W.ι ⊤
    ⟨Classical.arbitrary W, trivial⟩
  let := MMP.Mori.functionFieldAlgebra sY
  let := MMP.Mori.functionFieldAlgebra (W.ι ≫ sY)
  rw [← MMP.Mori.toENat_trdeg_functionField (sX := W.ι ≫ sY),
    ← MMP.Mori.trdeg_functionField_eq_of_bijective sY W.ι hbij,
    MMP.Mori.toENat_trdeg_functionField (sX := sY)]

/-- A scheme `U` of finite Krull dimension `b` has a nonempty affine open subset of dimension `b`:
an affine open around a point of the smallest member of a chain of irreducible closed subsets of
length `b` meets every member of the chain. -/
theorem Scheme.exists_isAffineOpen_topologicalKrullDim_eq {U : Scheme.{u}} {b : ℕ}
    (hb : topologicalKrullDim U = b) :
    ∃ V : U.Opens, IsAffineOpen V ∧ Nonempty V ∧ topologicalKrullDim V = b := by
  obtain ⟨l, rfl⟩ := Order.le_krullDim_iff.mp hb.ge
  obtain ⟨x, hx⟩ := (l 0).2.nonempty
  obtain ⟨V, hVaff, hxV, -⟩ := (TopologicalSpace.Opens.isBasis_iff_nbhd.mp U.isBasis_affineOpens)
    (show x ∈ (⊤ : U.Opens) from trivial)
  let ι := Scheme.Opens.ι V
  let l' : LTSeries
      {Z : TopologicalSpace.IrreducibleCloseds U | (ι ⁻¹' (Z : Set U)).Nonempty} :=
    LTSeries.mk l.length (fun i => ⟨l i, ⟨x, hxV⟩, l.monotone (Fin.zero_le i) hx⟩)
      (fun _ _ hij => l.strictMono hij)
  have h1 : (l.length : WithBot ℕ∞) ≤ topologicalKrullDim V := by
    rw [topologicalKrullDim, Order.krullDim_eq_of_orderIso
      (TopologicalSpace.IrreducibleCloseds.orderIsoOfIsOpenEmbedding ι ι.isOpenEmbedding)]
    exact Order.LTSeries.length_le_krullDim l'
  exact ⟨V, hVaff, ⟨⟨x, hxV⟩⟩,
    le_antisymm (ι.isOpenEmbedding.isInducing.topologicalKrullDim_le.trans hb.le) h1⟩

end AlgebraicGeometry

namespace MMP.Mori

namespace DivisorWithCoeffs

variable {X : Scheme.{u}}

/-- Restriction of divisors to an open subscheme commutes with scalar multiplication. -/
@[simp]
theorem restrictOpen_smul {R S : Type*} [Zero S] [SMulZeroClass R S] (W : X.Opens) (r : R)
    (D : DivisorWithCoeffs S X) : (r • D).restrictOpen W = r • D.restrictOpen W :=
  Finsupp.ext fun _ => rfl

/-- Rounding down commutes with restriction to an open subscheme: `⌊D|_W⌋ = ⌊D⌋|_W`. -/
theorem roundDown_restrictOpen {R : Type*} [Ring R] [LinearOrder R] [IsOrderedRing R]
    [FloorRing R] (W : X.Opens) (D : DivisorWithCoeffs R X) :
    (D.restrictOpen W).roundDown = D.roundDown.restrictOpen W :=
  ext' fun _ => by simp only [coeff_roundDown, coeff_restrictOpen]

end DivisorWithCoeffs

variable {X U : Scheme.{u}} [IsIntegral X] [IsLocallyNoetherian X] [IsNormal X] (π : X ⟶ U)
  (V : U.Opens) [Nonempty (π ⁻¹ᵁ V)]

/-- **The generic rank of a divisorial sheaf is local on the base.** For a divisor `D` on a normal
integral scheme `X`, a morphism `π : X ⟶ U` and an open `V ⊆ U` with `π⁻¹(V)` nonempty, the
generic rank of `(π ∣_ V)_* 𝒪(D|_{π⁻¹(V)})` is that of `π_* 𝒪_X(D)`. -/
theorem relativeGenericRank_morphismRestrict_divisorialSheaf (D : Divisor X) :
    relativeGenericRank (π ∣_ V) (Divisor.divisorialSheaf (D.restrictOpen (π ⁻¹ᵁ V))) =
      relativeGenericRank π D.divisorialSheaf := by
  rw [← relativeGenericRank_morphismRestrict π V]
  unfold relativeGenericRank
  exact Scheme.Modules.fiberRank_eq_of_iso
    ((Scheme.Modules.pushforward (π ∣_ V)).mapIso (D.divisorialSheafRestrictOpenIso _)) _

/-- The generic rank of `(π ∣_ V)_* 𝒪(⌊m D|_{π⁻¹(V)}⌋)` is that of `π_* 𝒪_X(⌊mD⌋)`, the form in
which `relativeGenericRank_morphismRestrict_divisorialSheaf` enters relative bigness. -/
theorem relativeGenericRank_morphismRestrict_roundDown_smul {R : Type*} [Ring R] [LinearOrder R]
    [IsOrderedRing R] [FloorRing R] (D : DivisorWithCoeffs R X) (m : R) :
    relativeGenericRank (π ∣_ V)
        (m • D.restrictOpen (π ⁻¹ᵁ V)).roundDown.divisorialSheaf =
      relativeGenericRank π (m • D).roundDown.divisorialSheaf := by
  rw [← DivisorWithCoeffs.restrictOpen_smul, DivisorWithCoeffs.roundDown_restrictOpen,
    relativeGenericRank_morphismRestrict_divisorialSheaf]

end MMP.Mori
