module

public import Mathlib
public import MMP.Attr
public import MMP.AlgebraicGeometry.Singularities.MultiplierIdeal.Basic
public import MMP.AlgebraicGeometry.Singularities.Discrepancy.Basic
public import MMP.AlgebraicGeometry.Singularities.LocalGenerator
public import MMP.AlgebraicGeometry.Divisor.SmoothRDivisors
public import MMP.AlgebraicGeometry.Intersection.CartierRestriction
public import MMP.AlgebraicGeometry.Divisor.SmoothWeilCartier

/-!
# Orders of forms along prime divisors, through local generators

Let `Z` be an integral scheme over a field `k` on which `Ω^n_{Z/k}` is invertible. Near every
point, `Ω^n_{Z/k}` has a generator `s₀` on an affine open `V`, and there are functions
`g₁, …, gₙ` on `V` with `dg₁ ∧ ⋯ ∧ dgₙ = d s₀` and `dg₁ ∧ ⋯ ∧ dgₙ ≠ 0` in `Ω^n_{k(Z)/k}`.
The order along a prime divisor `Γ` meeting `V` of a rational `m`-canonical form `ω` is then
`ord_Γ(ω) = m ord_Γ(d) + ord_Γ(ω / (dg₁ ∧ ⋯ ∧ dgₙ)^{⊗m})`.

For a dominant morphism `φ : Y ⟶ X` of such schemes, with `K` the divisor of the Jacobian section
`φ^* Ω^n_X → Ω^n_Y`, the same computation on `Y` gives, along every prime divisor `E` of `Y`
with `φ(η_E) ∈ V`, a local equation `r` of `K` at `η_E` with
`ord_E(φ^*ω) = m (ord_E(φ^*d) + ord_E(r)) + ord_E(φ^*(ω / (dg₁ ∧ ⋯ ∧ dgₙ)^{⊗m}))`.

## Main definitions

* `MMP.Intersection.formsOfSections`: the `n`-form `dg₁ ∧ ⋯ ∧ dgₙ` of `k(Z)` attached to
  sections `g₁, …, gₙ` over a nonempty open.

## Main results

* `AlgebraicGeometry.Scheme.ord_algebraMap_stalk`: the order along a point of coheight one of an
  element of the local ring is its order there.
* `AlgebraicGeometry.functionFieldMap_germToFunctionField_app`: the pull-back of rational
  functions along a dominant morphism sends a section `s` to `φ^♯ s`.
* `MMP.Intersection.exists_isTrivializingGenerator_smul_eq_gen`: local generators of `Ω^n`
  together with a nonvanishing wedge of differentials of functions.
* `MMP.Intersection.ordForm_eq_of_smul_eq_gen`: the order of a form along a prime divisor
  through such a generator.
* `MMP.Intersection.ordForm_pullbackRationalPluriForms_eq_of_isDivisorOfHom`: the order of a
  pulled-back form, in terms of a local equation of the divisor of the Jacobian section.
* `MMP.Intersection.exists_unit_mul_eq_mul_of_forall_ord_eq`: in a factorial local ring, a
  fraction is determined up to a unit by its orders along the prime divisors through the point.
-/

@[expose] public section

universe u

open CategoryTheory AlgebraicGeometry
open MMP.Mori (RationalPluriForms pullbackRationalPluriForms)
open TopologicalSpace
open Stacks.RelativeDifferentialStalkMap
open MMP.Positivity (formsBaseChange specStalkAlgebra surjective_algebraMap_stalk_Spec)
open Opposite

noncomputable section

namespace AlgebraicGeometry

/-- The order along a point of coheight one of the image in `k(Z)` of a nonzero element of the
local ring is the order of the element. -/
theorem Scheme.ord_algebraMap_stalk {Z : Scheme.{u}} [IsIntegral Z] [IsLocallyNoetherian Z]
    {z : Z} (hz : Order.coheight z = 1) {a : Z.presheaf.stalk z} (ha : a ≠ 0) :
    Z.ord (algebraMap (Z.presheaf.stalk z) Z.functionField a) z =
      ((Ring.ord (Z.presheaf.stalk z) a).toNat : ℤ) := by
  have hne : algebraMap (Z.presheaf.stalk z) Z.functionField a ≠ 0 :=
    (map_ne_zero_iff _ (IsFractionRing.injective (Z.presheaf.stalk z) Z.functionField)).mpr ha
  have : Ring.KrullDimLE 1 (Z.presheaf.stalk z) := krullDimLE_of_coheight_le hz.le
  rw [Scheme.ord_eq_iff hz hne]
  change Ring.ordFrac (Z.presheaf.stalk z) _ = _
  rw [Ring.ordFrac_eq_ord (Z.presheaf.stalk z) (K := Z.functionField) ha]
  have hnz : a ∈ nonZeroDivisors (Z.presheaf.stalk z) := mem_nonZeroDivisors_of_ne_zero ha
  simp only [Ring.ordMonoidWithZeroHom, MonoidWithZeroHom.coe_mk, ZeroHom.coe_mk, hnz, if_true]
  rw [← ENat.natCast_toNat (Ring.ord_ne_top hnz)]
  simp

/-- The pull-back of rational functions along a dominant morphism `φ` sends the rational function
of `s ∈ Γ(X, V)` to that of `φ^♯ s`. -/
theorem functionFieldMap_germToFunctionField_app {X Y : Scheme.{u}} [IsIntegral X]
    [IsIntegral Y] (φ : Y ⟶ X) [IsDominant φ] {V : X.Opens} [Nonempty V] [Nonempty (φ ⁻¹ᵁ V)]
    (s : Γ(X, V)) :
    functionFieldMap φ (X.germToFunctionField V s) =
      Y.germToFunctionField (φ ⁻¹ᵁ V) (φ.app V s) := by
  obtain ⟨⟨η, hη⟩⟩ := ‹Nonempty (φ ⁻¹ᵁ V)›
  rw [← Scheme.algebraMap_germ_eq_germToFunctionField (X := X) (x := φ η) hη s,
    MMP.Mori.functionFieldMap_algebraMap_stalk φ η, Scheme.Hom.germ_stalkMap_apply φ V η hη,
    Scheme.algebraMap_germ_eq_germToFunctionField (X := Y) (x := η) hη]

end AlgebraicGeometry

namespace MMP.Intersection

section StalkForms

variable {k : Type u} [Field k] {Z : Scheme.{u}} (sZ : Z ⟶ Spec (.of k))

/-- `k → 𝒪_{Z,z}` on the `ToType` model of the stalk. -/
@[instance_reducible]
private def stalkAlgebraToType (z : Z) : Algebra k (ToType (Z.sheaf.presheaf.stalk z)) :=
  MMP.Mori.stalkAlgebra sZ z

/-- The identity `𝒪_{Z,z} → 𝒪_{Z,z}` from the `ToType` model. -/
@[instance_reducible]
private def stalkIdAlgebra (z : Z) :
    Algebra (ToType (Z.sheaf.presheaf.stalk z)) (Z.presheaf.stalk z) :=
  (RingHom.id (Z.presheaf.stalk z)).toAlgebra

private theorem isScalarTower_specStalk (z : Z) :
    letI := algebraStalkMap sZ z
    letI := specStalkAlgebra (sZ z)
    letI := stalkAlgebraToType sZ z
    IsScalarTower k (ToType ((Spec (.of k)).presheaf.stalk (sZ z)))
      (ToType (Z.sheaf.presheaf.stalk z)) := by
  let := algebraStalkMap sZ z
  let := specStalkAlgebra (sZ z)
  let := stalkAlgebraToType sZ z
  refine IsScalarTower.of_algebraMap_eq' ?_
  have h : (Scheme.ΓSpecIso (.of k)).inv ≫ sZ.appTop ≫ Z.presheaf.germ ⊤ z (Opens.mem_top _) =
      StructureSheaf.toStalk k (sZ z) ≫ sZ.stalkMap z := by
    change _ = ((Scheme.ΓSpecIso (.of k)).inv ≫ (Spec (.of k)).presheaf.germ ⊤ _ trivial) ≫ _
    erw [Category.assoc, Scheme.Hom.germ_stalkMap sZ ⊤ z trivial]
    rfl
  exact congrArg CommRingCat.Hom.hom h

private theorem isScalarTower_stalkToType (z : Z) :
    letI := stalkAlgebraToType sZ z
    letI := stalkIdAlgebra z
    letI := MMP.Mori.stalkAlgebra sZ z
    IsScalarTower k (ToType (Z.sheaf.presheaf.stalk z)) (Z.presheaf.stalk z) := by
  letI := stalkAlgebraToType sZ z
  letI := stalkIdAlgebra z
  letI := MMP.Mori.stalkAlgebra sZ z
  exact IsScalarTower.of_algebraMap_eq' rfl

/-- The germ map `(Ω^n_{Z/k})_z → Ω^n_{𝒪_{Z,z}/k}` of the `n`-forms of a scheme `Z` over `k`. -/
private def formsStalkToKaehler (n : ℕ) (z : Z) :
    letI := MMP.Mori.stalkAlgebra sZ z
    ↑(TopCat.Presheaf.stalk (C := Ab)
        ((Scheme.Hom.relativeDifferentials sZ).exteriorAlgebra.piece (n : ℤ)).val.presheaf z) →+
      ⋀[Z.presheaf.stalk z]^n Ω[Z.presheaf.stalk z⁄k] :=
  letI := algebraStalkMap sZ z
  letI := specStalkAlgebra (sZ z)
  letI := stalkAlgebraToType sZ z
  letI := stalkIdAlgebra z
  letI := MMP.Mori.stalkAlgebra sZ z
  haveI := isScalarTower_specStalk sZ z
  haveI := isScalarTower_stalkToType sZ z
  (formsBaseChange k (ToType ((Spec (.of k)).presheaf.stalk (sZ z)))
    (ToType (Z.sheaf.presheaf.stalk z)) (Z.presheaf.stalk z)
    (surjective_algebraMap_stalk_Spec _) n).toAddMonoidHom.comp
      (formsStalkEquiv sZ n z).toAddEquiv.toAddMonoidHom

/-- `formsStalkToKaehler` sends the germ of `dg₁ ∧ ⋯ ∧ dgₙ` to `d(g₁)_z ∧ ⋯ ∧ d(gₙ)_z`. -/
private theorem formsStalkToKaehler_germ_gen (n : ℕ) {V : Z.Opens} {z : Z} (hz : z ∈ V)
    (g : Fin n → Γ(Z, V)) :
    letI := MMP.Mori.stalkAlgebra sZ z
    formsStalkToKaehler sZ n z
        (TopCat.Presheaf.germ ((Scheme.Hom.relativeDifferentials sZ).exteriorAlgebra.piece
          (n : ℤ)).val.presheaf V z hz (Stacks.DeRham.FormsGenerators.gen sZ V g)) =
      exteriorPower.ιMulti _ n fun i =>
        KaehlerDifferential.D k (Z.presheaf.stalk z) (Z.presheaf.germ V z hz (g i)) := by
  let := algebraStalkMap sZ z
  let := specStalkAlgebra (sZ z)
  let := stalkAlgebraToType sZ z
  let := stalkIdAlgebra z
  let := MMP.Mori.stalkAlgebra sZ z
  have := isScalarTower_specStalk sZ z
  have := isScalarTower_stalkToType sZ z
  change formsBaseChange k (ToType ((Spec (.of k)).presheaf.stalk (sZ z)))
    (ToType (Z.sheaf.presheaf.stalk z)) (Z.presheaf.stalk z)
    (surjective_algebraMap_stalk_Spec _) n (formsStalkEquiv sZ n z _) = _
  rw [MMP.Intersection.formsStalkEquiv_germ_gen]
  exact MMP.Positivity.formsBaseChange_ιMulti _ _

/-- `formsStalkToKaehler` is semilinear along the germ map. -/
private theorem formsStalkToKaehler_germ_smul (n : ℕ) {V : Z.Opens} {z : Z} (hz : z ∈ V)
    (r : Γ(Z, V)) (ω : Γ(Scheme.Hom.relativeDifferentialForms sZ (n : ℤ), V)) :
    letI := MMP.Mori.stalkAlgebra sZ z
    formsStalkToKaehler sZ n z
        (TopCat.Presheaf.germ ((Scheme.Hom.relativeDifferentials sZ).exteriorAlgebra.piece
          (n : ℤ)).val.presheaf V z hz (r • ω)) =
      Z.presheaf.germ V z hz r • formsStalkToKaehler sZ n z
        (TopCat.Presheaf.germ ((Scheme.Hom.relativeDifferentials sZ).exteriorAlgebra.piece
          (n : ℤ)).val.presheaf V z hz ω) := by
  let := algebraStalkMap sZ z
  let := specStalkAlgebra (sZ z)
  let := stalkAlgebraToType sZ z
  let := stalkIdAlgebra z
  let := MMP.Mori.stalkAlgebra sZ z
  have := isScalarTower_specStalk sZ z
  have := isScalarTower_stalkToType sZ z
  change formsBaseChange k (ToType ((Spec (.of k)).presheaf.stalk (sZ z)))
    (ToType (Z.sheaf.presheaf.stalk z)) (Z.presheaf.stalk z)
    (surjective_algebraMap_stalk_Spec _) n (formsStalkEquiv sZ n z _) = _ •
    formsBaseChange k (ToType ((Spec (.of k)).presheaf.stalk (sZ z)))
    (ToType (Z.sheaf.presheaf.stalk z)) (Z.presheaf.stalk z)
    (surjective_algebraMap_stalk_Spec _) n (formsStalkEquiv sZ n z _)
  rw [MMP.Intersection.formsStalkEquiv_germ_smul, LinearMap.map_smul]
  exact (algebraMap_smul (Z.presheaf.stalk z) _ _).symm

/-- A trivializing generator of `Ω^n` generates `Ω^n_{𝒪_{Z,z}/k}` at every point of its open. -/
private theorem span_formsStalkToKaehler_eq_top (n : ℕ) {V : Z.Opens} {z : Z} (hz : z ∈ V)
    {e : Γ(Scheme.Hom.relativeDifferentialForms sZ (n : ℤ), V)}
    (he : IsTrivializingGenerator (Scheme.Hom.relativeDifferentialForms sZ (n : ℤ)) V e) :
    letI := MMP.Mori.stalkAlgebra sZ z
    Submodule.span (Z.presheaf.stalk z) {(formsStalkToKaehler sZ n z
      (TopCat.Presheaf.germ ((Scheme.Hom.relativeDifferentials sZ).exteriorAlgebra.piece
          (n : ℤ)).val.presheaf V z hz e))} = ⊤ := by
  let := MMP.Mori.stalkAlgebra sZ z
  rw [eq_top_iff, ← exteriorPower.ιMulti_span_of_span _ n
    (hs := KaehlerDifferential.span_range_derivation k (Z.presheaf.stalk z)), Submodule.span_le]
  rintro _ ⟨a, ha, rfl⟩
  choose b hb using fun i => ha (Set.mem_range_self i)
  obtain ⟨V₀, hy₀, g, hg⟩ := exists_germ_eq_of_fin z b
  have e1 : exteriorPower.ιMulti _ n a = formsStalkToKaehler sZ n z
      (TopCat.Presheaf.germ ((Scheme.Hom.relativeDifferentials sZ).exteriorAlgebra.piece
        (n : ℤ)).val.presheaf V₀ z hy₀ (Stacks.DeRham.FormsGenerators.gen sZ V₀ g)) := by
    rw [formsStalkToKaehler_germ_gen]
    exact congrArg (exteriorPower.ιMulti _ n) (funext fun i => by rw [hg i, hb i])
  obtain ⟨-, τ', -, hτ', -⟩ := MMP.Positivity.exists_res_forms sZ n
    (inf_le_left : V₀ ⊓ V ≤ V₀) 0 (Stacks.DeRham.FormsGenerators.gen sZ V₀ g)
  obtain ⟨c, hc⟩ := ((he.res (inf_le_right : V₀ ⊓ V ≤ V)).bijective).2 τ'
  have hc' : c • (Scheme.Hom.relativeDifferentialForms sZ (n : ℤ)).presheaf.map
      (homOfLE (inf_le_right : V₀ ⊓ V ≤ V)).op e = τ' := hc
  have hW : z ∈ V₀ ⊓ V := ⟨hy₀, hz⟩
  refine Submodule.mem_span_singleton.mpr ⟨Z.presheaf.germ (V₀ ⊓ V) z hW c, ?_⟩
  have h1 := formsStalkToKaehler_germ_smul sZ n hW c
    ((Scheme.Hom.relativeDifferentialForms sZ (n : ℤ)).presheaf.map
      (homOfLE (inf_le_right : V₀ ⊓ V ≤ V)).op e)
  have h2 : TopCat.Presheaf.germ ((Scheme.Hom.relativeDifferentials sZ).exteriorAlgebra.piece
      (n : ℤ)).val.presheaf (V₀ ⊓ V) z hW
      ((Scheme.Hom.relativeDifferentialForms sZ (n : ℤ)).presheaf.map
        (homOfLE (inf_le_right : V₀ ⊓ V ≤ V)).op e) =
      TopCat.Presheaf.germ ((Scheme.Hom.relativeDifferentials sZ).exteriorAlgebra.piece
        (n : ℤ)).val.presheaf V z hz e :=
    TopCat.Presheaf.germ_res_apply _ (homOfLE (inf_le_right : V₀ ⊓ V ≤ V)) z hW e
  rw [h2, hc', hτ' z hW] at h1
  exact h1.symm.trans e1.symm

end StalkForms

section Orders

variable {k : Type u} [Field k] {Z : Scheme.{u}} {sZ : Z ⟶ Spec (.of k)}

/-- The order of a form along a prime divisor, computed in a basis of the line of top forms:
if `σ` generates `Ω^n_{𝒪_{Z,Γ}/k}` and `b` is a basis of `Ω^n_{k(Z)/k}` with `b = c • σ`, then
`ord_Γ(τ) = m ord_Γ(c) + ord_Γ(τ / b^{⊗m})`. -/
private theorem ordForm_eq_add_ord [IsIntegral Z] [IsLocallyNoetherian Z] {n : ℕ} {m : ℤ}
    (Γ : MMP.Mori.PrimeDivisor Z) (τ : RationalPluriForms sZ n m) (hτ : τ ≠ 0) :
    letI := MMP.Mori.stalkAlgebra sZ Γ.genericPoint
    letI := MMP.Mori.functionFieldAlgebra sZ
    haveI := MMP.Mori.isScalarTower_stalk_functionField sZ Γ.genericPoint
    ∀ {σ : ⋀[Γ.localRing]^n Ω[Γ.localRing⁄k]} (hσ : Submodule.span Γ.localRing {σ} = ⊤)
      (h0 : MMP.Mori.topFormsMap k Γ.localRing Z.functionField n σ ≠ 0)
      (b : Module.Basis Unit Z.functionField (⋀[Z.functionField]^n Ω[Z.functionField⁄k]))
      (c : Z.functionField) (hc : c ≠ 0)
      (hb : b () = c • MMP.Mori.topFormsMap k Γ.localRing Z.functionField n σ),
      Γ.ordForm τ = m * Z.ord c Γ.genericPoint +
        Z.ord ((MMP.Mori.ZTensorPower.basis b m).repr τ ()) Γ.genericPoint := by
  let := MMP.Mori.stalkAlgebra sZ Γ.genericPoint
  let := MMP.Mori.functionFieldAlgebra sZ
  have := MMP.Mori.isScalarTower_stalk_functionField sZ Γ.genericPoint
  intro σ hσ h0 b c hc hb
  rw [MMP.Mori.PrimeDivisor.ordForm_eq Γ τ hσ h0]
  have h1 : MMP.Mori.topFormsBasis Γ.localRing hσ h0 () = c⁻¹ • b () := by
    rw [MMP.Mori.topFormsBasis_apply, hb, smul_smul, inv_mul_cancel₀ hc, one_smul]
  have h2 := MMP.Mori.ZTensorPower.basis_repr_of_eq_smul h1 m τ
  have hr := MMP.Mori.repr_ne_zero_of_ne_zero b (m := m) hτ
  change Z.ord ((MMP.Mori.ZTensorPower.basis (MMP.Mori.topFormsBasis Γ.localRing hσ h0) m).repr
    τ ()) Γ.genericPoint = _
  rw [h2, inv_zpow, inv_inv, Scheme.ord_mul (zpow_ne_zero m hc) hr, MMP.Mori.ord_zpow _ hc]

end Orders

section Sections

variable {k : Type u} [Field k] {Z : Scheme.{u}} {sZ : Z ⟶ Spec (.of k)}

/-- The `n`-form `dg₁ ∧ ⋯ ∧ dgₙ` in `Ω^n_{k(Z)/k}` of sections `gᵢ` over a nonempty open. -/
def formsOfSections [IsIntegral Z] (V : Z.Opens) [Nonempty V] (n : ℕ)
    (g : Fin n → Γ(Z, V)) :
    letI := MMP.Mori.functionFieldAlgebra sZ
    ⋀[Z.functionField]^n Ω[Z.functionField⁄k] :=
  letI := MMP.Mori.functionFieldAlgebra sZ
  exteriorPower.ιMulti _ n fun i =>
    KaehlerDifferential.D k Z.functionField (Z.germToFunctionField V (g i))

/-- The image in `Ω^n_{k(Z)/k}` of the germ of `dg₁ ∧ ⋯ ∧ dgₙ` at `z` is `formsOfSections`. -/
private theorem topFormsMap_formsStalkToKaehler_gen [IsIntegral Z] (n : ℕ) {V : Z.Opens}
    {z : Z} (hz : z ∈ V) (g : Fin n → Γ(Z, V)) :
    haveI : Nonempty V := ⟨⟨z, hz⟩⟩
    letI := MMP.Mori.stalkAlgebra sZ z
    letI := MMP.Mori.functionFieldAlgebra sZ
    haveI := MMP.Mori.isScalarTower_stalk_functionField sZ z
    MMP.Mori.topFormsMap k (Z.presheaf.stalk z) Z.functionField n (formsStalkToKaehler sZ n z
      (TopCat.Presheaf.germ ((Scheme.Hom.relativeDifferentials sZ).exteriorAlgebra.piece
          (n : ℤ)).val.presheaf V z hz (Stacks.DeRham.FormsGenerators.gen sZ V g))) =
      formsOfSections (sZ := sZ) V n g := by
  haveI : Nonempty V := ⟨⟨z, hz⟩⟩
  let := MMP.Mori.stalkAlgebra sZ z
  let := MMP.Mori.functionFieldAlgebra sZ
  have := MMP.Mori.isScalarTower_stalk_functionField sZ z
  rw [formsStalkToKaehler_germ_gen, MMP.Mori.topFormsMap_ιMulti]
  refine congrArg (exteriorPower.ιMulti _ n) (funext fun i => ?_)
  rw [KaehlerDifferential.map_D, Scheme.algebraMap_germ_eq_germToFunctionField]

/-- The image in `Ω^n_{k(Z)/k}` of the germ of `r • ω` at `z` is the image of `r` times that of
`ω`. -/
private theorem topFormsMap_formsStalkToKaehler_smul [IsIntegral Z] (n : ℕ) {V : Z.Opens}
    {z : Z} (hz : z ∈ V) (r : Γ(Z, V))
    (ω : Γ(Scheme.Hom.relativeDifferentialForms sZ (n : ℤ), V)) :
    haveI : Nonempty V := ⟨⟨z, hz⟩⟩
    letI := MMP.Mori.stalkAlgebra sZ z
    letI := MMP.Mori.functionFieldAlgebra sZ
    haveI := MMP.Mori.isScalarTower_stalk_functionField sZ z
    MMP.Mori.topFormsMap k (Z.presheaf.stalk z) Z.functionField n (formsStalkToKaehler sZ n z
      (TopCat.Presheaf.germ ((Scheme.Hom.relativeDifferentials sZ).exteriorAlgebra.piece
          (n : ℤ)).val.presheaf V z hz (r • ω))) =
      Z.germToFunctionField V r • MMP.Mori.topFormsMap k (Z.presheaf.stalk z) Z.functionField n
        (formsStalkToKaehler sZ n z
          (TopCat.Presheaf.germ ((Scheme.Hom.relativeDifferentials sZ).exteriorAlgebra.piece
            (n : ℤ)).val.presheaf V z hz ω)) := by
  haveI : Nonempty V := ⟨⟨z, hz⟩⟩
  let := MMP.Mori.stalkAlgebra sZ z
  let := MMP.Mori.functionFieldAlgebra sZ
  have := MMP.Mori.isScalarTower_stalk_functionField sZ z
  rw [formsStalkToKaehler_germ_smul, map_smul, ← algebraMap_smul Z.functionField,
    Scheme.algebraMap_germ_eq_germToFunctionField]

/-- **A local generator of `Ω^n` and a nonvanishing wedge of differentials of functions.** Around
every point of an integral scheme `Z` locally of finite type over `k`, with invertible `Ω^n` and
nonzero `Ω^n_{k(Z)/k}`, there are an affine open `V`, a trivializing generator `s₀` of `Ω^n` on
`V`, and sections `g₁, …, gₙ`, `d` with `dg₁ ∧ ⋯ ∧ dgₙ = d • s₀` and with nonzero image in
`Ω^n_{k(Z)/k}`. -/
theorem exists_isTrivializingGenerator_smul_eq_gen [IsIntegral Z] [LocallyOfFiniteType sZ]
    {n : ℕ} [Stacks.Ample.IsInvertibleModule Z (Scheme.Hom.relativeDifferentialForms sZ (n : ℤ))]
    (hnt : letI := MMP.Mori.functionFieldAlgebra sZ;
      Nontrivial (⋀[Z.functionField]^n Ω[Z.functionField⁄k])) (x : Z) :
    ∃ (V : Z.Opens) (hxV : x ∈ V)
      (s₀ : Γ(Scheme.Hom.relativeDifferentialForms sZ (n : ℤ), V)) (g : Fin n → Γ(Z, V))
      (d : Γ(Z, V)),
      IsTrivializingGenerator (Scheme.Hom.relativeDifferentialForms sZ (n : ℤ)) V s₀ ∧
        d • s₀ = Stacks.DeRham.FormsGenerators.gen sZ V g ∧
        (haveI : Nonempty V := ⟨⟨x, hxV⟩⟩; formsOfSections (sZ := sZ) V n g ≠ 0) := by
  obtain ⟨V₁, -, s₁, hx₁, hs₁⟩ := exists_isTrivializingGenerator
    (Scheme.Hom.relativeDifferentialForms sZ (n : ℤ)) (V := ⊤) (x := x) trivial
  obtain ⟨_, ⟨V, hVaff, rfl⟩, hxV, hVV₁⟩ :=
    Z.isBasis_affineOpens.exists_subset_of_mem_open hx₁ V₁.isOpen
  have hV' : IsAffineOpen V := hVaff
  haveI : Nonempty V := ⟨⟨x, hxV⟩⟩
  have hs₀ := hs₁.res (hVV₁ : V ≤ V₁)
  let := MMP.Mori.sectionAlgebra sZ V
  have := MMP.Mori.isScalarTower_section_functionField sZ V
  have := MMP.Mori.finiteType_sectionAlgebra sZ hV'
  obtain ⟨s, hs⟩ := (Algebra.FiniteType.out : (⊤ : Subalgebra k Γ(Z, V)).FG)
  have : IsFractionRing Γ(Z, V) Z.functionField :=
    functionField_isFractionRing_of_isAffineOpen Z V hV'
  let := MMP.Mori.functionFieldAlgebra sZ
  have hspan := MMP.Mori.span_range_topFormsFamily (k := k) (d := n) Z.functionField
    (nonZeroDivisors Γ(Z, V)) hs
  obtain ⟨I, hI⟩ : ∃ I, MMP.Mori.topFormsFamily k Z.functionField s n I ≠ 0 := by
    by_contra h
    push Not at h
    have : Submodule.span Z.functionField
        (Set.range (MMP.Mori.topFormsFamily k Z.functionField s n)) = ⊥ :=
      Submodule.span_eq_bot.mpr (by rintro _ ⟨I, rfl⟩; exact h I)
    rw [hspan] at this
    exact top_ne_bot this
  obtain ⟨d', hd'⟩ := hs₀.bijective.2 (Stacks.DeRham.FormsGenerators.gen sZ V
    fun i => (I i : Γ(Z, V)))
  refine ⟨V, hxV, _, fun i => (I i : Γ(Z, V)), d', hs₀, hd', ?_⟩
  have heq : formsOfSections (sZ := sZ) V n (fun i => (I i : Γ(Z, V))) =
      MMP.Mori.topFormsFamily k Z.functionField s n I := by
    simp only [formsOfSections, MMP.Mori.topFormsFamily, KaehlerDifferential.map_D]
    rfl
  rwa [heq]

/-- **The order of a form along a prime divisor through a local generator.** Let `s₀` be a
trivializing generator of `Ω^n_Z` on `V` and `d • s₀ = dg₁ ∧ ⋯ ∧ dgₙ`, with
`dg₁ ∧ ⋯ ∧ dgₙ ≠ 0` in `Ω^n_{k(Z)/k}`. Then `d ≠ 0` in `k(Z)`, and the order along every prime
divisor `Γ` meeting `V` of a nonzero `m`-canonical form `ω` is
`m ord_Γ(d) + ord_Γ(ω / (dg₁ ∧ ⋯ ∧ dgₙ)^{⊗m})`. -/
theorem ordForm_eq_of_smul_eq_gen [IsIntegral Z] [IsLocallyNoetherian Z] {n : ℕ}
    {V : Z.Opens} [Nonempty V] {s₀ : Γ(Scheme.Hom.relativeDifferentialForms sZ (n : ℤ), V)}
    (hs₀ : IsTrivializingGenerator (Scheme.Hom.relativeDifferentialForms sZ (n : ℤ)) V s₀)
    {g : Fin n → Γ(Z, V)} {d : Γ(Z, V)} (hd : d • s₀ = Stacks.DeRham.FormsGenerators.gen sZ V g)
    (hσg : formsOfSections (sZ := sZ) V n g ≠ 0) :
    letI := MMP.Mori.functionFieldAlgebra sZ
    Z.germToFunctionField V d ≠ 0 ∧
    ∀ (Γ : MMP.Mori.PrimeDivisor Z), Γ.genericPoint ∈ V →
      ∀ {m : ℤ} (ω : RationalPluriForms sZ n m), ω ≠ 0 →
      ∀ (b : Module.Basis Unit Z.functionField (⋀[Z.functionField]^n Ω[Z.functionField⁄k])),
        b () = formsOfSections (sZ := sZ) V n g →
        Γ.ordForm ω = m * Z.ord (Z.germToFunctionField V d) Γ.genericPoint +
          Z.ord ((MMP.Mori.ZTensorPower.basis b m).repr ω ()) Γ.genericPoint := by
  let := MMP.Mori.functionFieldAlgebra sZ
  haveI : Nontrivial (⋀[Z.functionField]^n Ω[Z.functionField⁄k]) := nontrivial_of_ne _ _ hσg
  have key : ∀ z (hz : z ∈ V),
      letI := MMP.Mori.stalkAlgebra sZ z
      haveI := MMP.Mori.isScalarTower_stalk_functionField sZ z
      Submodule.span (Z.presheaf.stalk z) {(formsStalkToKaehler sZ n z
        (TopCat.Presheaf.germ ((Scheme.Hom.relativeDifferentials sZ).exteriorAlgebra.piece
          (n : ℤ)).val.presheaf V z hz s₀))} = ⊤ ∧
      MMP.Mori.topFormsMap k (Z.presheaf.stalk z) Z.functionField n (formsStalkToKaehler sZ n z
        (TopCat.Presheaf.germ ((Scheme.Hom.relativeDifferentials sZ).exteriorAlgebra.piece
          (n : ℤ)).val.presheaf V z hz s₀)) ≠ 0 ∧
      formsOfSections (sZ := sZ) V n g = Z.germToFunctionField V d •
        MMP.Mori.topFormsMap k (Z.presheaf.stalk z) Z.functionField n (formsStalkToKaehler sZ n z
          (TopCat.Presheaf.germ ((Scheme.Hom.relativeDifferentials sZ).exteriorAlgebra.piece
            (n : ℤ)).val.presheaf V z hz s₀)) := by
    intro z hz
    let := MMP.Mori.stalkAlgebra sZ z
    have := MMP.Mori.isScalarTower_stalk_functionField sZ z
    have hspan := span_formsStalkToKaehler_eq_top sZ n hz hs₀
    refine ⟨hspan, MMP.Mori.topFormsMap_ne_zero_of_span_eq_top hspan, ?_⟩
    have e1 := topFormsMap_formsStalkToKaehler_gen (sZ := sZ) n hz g
    rw [← hd, topFormsMap_formsStalkToKaehler_smul] at e1
    exact e1.symm
  have hd0 : ∀ z (hz : z ∈ V), Z.germToFunctionField V d ≠ 0 := fun z hz h0 => by
    obtain ⟨-, -, h3⟩ := key z hz
    rw [h0, zero_smul] at h3
    exact hσg h3
  obtain ⟨⟨z, hz⟩⟩ := ‹Nonempty V›
  refine ⟨hd0 z hz, fun Γ hΓ m ω hω b hb => ?_⟩
  obtain ⟨h1, h2, h3⟩ := key Γ.genericPoint hΓ
  let := MMP.Mori.stalkAlgebra sZ Γ.genericPoint
  have := MMP.Mori.isScalarTower_stalk_functionField sZ Γ.genericPoint
  exact ordForm_eq_add_ord Γ ω hω h1 h2 b _ (hd0 z hz) (hb.trans h3)

end Sections

section Jacobian

variable {k : Type u} [Field k] {X Y : Scheme.{u}}

/-- The Jacobian section near a point of `Y`: let `d • s₀ = dg₁ ∧ ⋯ ∧ dgₙ` on `V ⊆ X` with
`s₀` a trivializing generator of `Ω^n_X`. Around every `η ∈ φ⁻¹V` there are a trivializing
generator `e'` of `Ω^n_Y`, and a local equation `r` of the divisor of the Jacobian section, such
that the germ of `d(φ^♯g₁) ∧ ⋯ ∧ d(φ^♯gₙ)` is `φ^♯d · r` times the germ of `e'`. -/
private theorem exists_formsStalkToKaehler_gen_eq_smul (sX : X ⟶ Spec (.of k)) (φ : Y ⟶ X)
    {n : ℕ} [Stacks.Ample.IsInvertibleModule X (Scheme.Hom.relativeDifferentialForms sX (n : ℤ))]
    [Stacks.Ample.IsInvertibleModule Y
      (Scheme.Hom.relativeDifferentialForms (φ ≫ sX) (n : ℤ))]
    {K : Y.CartierDivisor} (hdiv : IsDivisorOfHom (jacobianSection sX φ n) K)
    {V : X.Opens} {s₀ : Γ(Scheme.Hom.relativeDifferentialForms sX (n : ℤ), V)}
    (hs₀ : IsTrivializingGenerator (Scheme.Hom.relativeDifferentialForms sX (n : ℤ)) V s₀)
    {g : Fin n → Γ(X, V)} {d : Γ(X, V)} (hd : d • s₀ = Stacks.DeRham.FormsGenerators.gen sX V g)
    {η : Y} (hη : η ∈ φ ⁻¹ᵁ V) :
    ∃ (U : Y.Opens) (hηU : η ∈ U)
      (e' : Γ(Scheme.Hom.relativeDifferentialForms (φ ≫ sX) (n : ℤ), U))
      (r : Γ(Y, U)),
      IsTrivializingGenerator (Scheme.Hom.relativeDifferentialForms (φ ≫ sX) (n : ℤ)) U e' ∧
      Y.presheaf.germ U η hηU r ∈ nonZeroDivisors (Y.presheaf.stalk η) ∧
      IsLocalEquationAt K η (stalkToTotalQuotient η (Y.presheaf.germ U η hηU r)) ∧
      letI := MMP.Mori.stalkAlgebra (φ ≫ sX) η
      formsStalkToKaehler (φ ≫ sX) n η
        (TopCat.Presheaf.germ ((Scheme.Hom.relativeDifferentials (φ ≫ sX)).exteriorAlgebra.piece
          (n : ℤ)).val.presheaf (φ ⁻¹ᵁ V) η hη
          (Stacks.DeRham.FormsGenerators.gen (φ ≫ sX) (φ ⁻¹ᵁ V) fun i => φ.app V (g i))) =
        (φ.stalkMap η (X.presheaf.germ V (φ η) hη d) * Y.presheaf.germ U η hηU r) •
          formsStalkToKaehler (φ ≫ sX) n η
            (TopCat.Presheaf.germ
              ((Scheme.Hom.relativeDifferentials (φ ≫ sX)).exteriorAlgebra.piece
                (n : ℤ)).val.presheaf U η hηU e') := by
  let M := Scheme.Hom.relativeDifferentialForms sX (n : ℤ)
  let Φ := jacobianSection sX φ n
  let L := (Scheme.Modules.pullback φ).obj M
  let e₀ := Stacks.RingedSpace.pullbackUnit φ.toLRSHom.toShHom M (op V) s₀
  have he₀ : IsTrivializingGenerator L (φ ⁻¹ᵁ V) e₀ :=
    (Stacks.SheafOfModules.pullbackGenerator φ M
      (Stacks.SheafOfModules.isInvertible_of_tensorInvertible (X := X.toRingedSpace) M) V
      ⟨s₀, hs₀⟩).2
  have hφ : φ.app V d • Φ.app (φ ⁻¹ᵁ V) e₀ =
      Stacks.DeRham.FormsGenerators.gen (φ ≫ sX) (φ ⁻¹ᵁ V) fun i => φ.app V (g i) :=
    smul_jacobianSection_app_pullbackUnit sX φ hd
  obtain ⟨U, hUV, a, hηU, ha⟩ := exists_isTrivializingGenerator
    (Scheme.Hom.relativeDifferentialForms (φ ≫ sX) (n : ℤ)) hη
  let e : Γ(L, U) := L.presheaf.map (homOfLE hUV).op e₀
  have heT : IsTrivializingGenerator L U e := he₀.res hUV
  obtain ⟨r, (hr : r • a = Φ.app U e)⟩ := ha.bijective.2 (Φ.app U e)
  obtain ⟨hu, hloc⟩ := hdiv.2.2 U e a heT ha r hr.symm
  have hres : Φ.app U e = (Scheme.Hom.relativeDifferentialForms (φ ≫ sX) (n : ℤ)).presheaf.map
      (homOfLE hUV).op (Φ.app (φ ⁻¹ᵁ V) e₀) :=
    MMP.Positivity.modulesHom_app_map Φ hUV e₀
  refine ⟨U, hηU, a, r, ha, hdiv.1 U e a heT ha r hr.symm η hηU, ⟨U, hηU, hu.unit, hloc, ?_⟩, ?_⟩
  · rw [IsUnit.unit_spec]
    exact germ_toTotalQuotient hηU r
  · let := MMP.Mori.stalkAlgebra (φ ≫ sX) η
    have h1 : (Scheme.Hom.relativeDifferentialForms (φ ≫ sX) (n : ℤ)).presheaf.map
        (homOfLE hUV).op
        (Stacks.DeRham.FormsGenerators.gen (φ ≫ sX) (φ ⁻¹ᵁ V) fun i => φ.app V (g i)) =
        (Y.presheaf.map (homOfLE hUV).op (φ.app V d) * r) • a := by
      rw [← hφ, Scheme.Modules.map_smul, ← hres, ← hr, mul_smul]
    have h2 := formsStalkToKaehler_germ_smul (φ ≫ sX) n hηU
      (Y.presheaf.map (homOfLE hUV).op (φ.app V d) * r) a
    have h3 : TopCat.Presheaf.germ
        ((Scheme.Hom.relativeDifferentials (φ ≫ sX)).exteriorAlgebra.piece
          (n : ℤ)).val.presheaf U η hηU
        ((Scheme.Hom.relativeDifferentialForms (φ ≫ sX) (n : ℤ)).presheaf.map (homOfLE hUV).op
          (Stacks.DeRham.FormsGenerators.gen (φ ≫ sX) (φ ⁻¹ᵁ V) fun i => φ.app V (g i))) =
        TopCat.Presheaf.germ ((Scheme.Hom.relativeDifferentials (φ ≫ sX)).exteriorAlgebra.piece
          (n : ℤ)).val.presheaf (φ ⁻¹ᵁ V) η hη
          (Stacks.DeRham.FormsGenerators.gen (φ ≫ sX) (φ ⁻¹ᵁ V) fun i => φ.app V (g i)) :=
      TopCat.Presheaf.germ_res_apply _ (homOfLE hUV) η hηU _
    rw [← h3, h1, h2, map_mul, TopCat.Presheaf.germ_res_apply,
      ← Scheme.Hom.germ_stalkMap_apply φ V η hη d]

variable {sX : X ⟶ Spec (.of k)} {φ : Y ⟶ X} [IsIntegral X] [IsIntegral Y] [IsDominant φ]

/-- The pull-back of `dg₁ ∧ ⋯ ∧ dgₙ ∈ Ω^n_{k(X)/k}` is `d(φ^♯ g₁) ∧ ⋯ ∧ d(φ^♯ gₙ)`. -/
private theorem topFormsMap_formsOfSections {V : X.Opens} [Nonempty V] [Nonempty (φ ⁻¹ᵁ V)]
    {n : ℕ} (g : Fin n → Γ(X, V)) :
    letI := MMP.Mori.functionFieldAlgebra sX
    letI := MMP.Mori.functionFieldAlgebra (φ ≫ sX)
    letI := MMP.Mori.functionFieldMapAlgebra φ
    haveI := MMP.Mori.isScalarTower_functionFieldMap sX φ
    MMP.Mori.topFormsMap k X.functionField Y.functionField n
        (formsOfSections (sZ := sX) V n g) =
      formsOfSections (sZ := φ ≫ sX) (φ ⁻¹ᵁ V) n fun i => φ.app V (g i) := by
  let := MMP.Mori.functionFieldAlgebra sX
  let := MMP.Mori.functionFieldAlgebra (φ ≫ sX)
  let := MMP.Mori.functionFieldMapAlgebra φ
  have := MMP.Mori.isScalarTower_functionFieldMap sX φ
  rw [formsOfSections, MMP.Mori.topFormsMap_ιMulti]
  refine congrArg (exteriorPower.ιMulti _ n) (funext fun i => ?_)
  rw [KaehlerDifferential.map_D]
  exact congrArg _ (functionFieldMap_germToFunctionField_app φ (g i))

/-- **The order of a pulled-back form along a prime divisor of `Y`.** Let `φ : Y ⟶ X` be a
dominant morphism of integral schemes over `k` whose function fields have one-dimensional
`Ω^n`, `K` the divisor of the Jacobian section `φ^* Ω^n_X → Ω^n_Y`, `s₀` a trivializing
generator of `Ω^n_X` on `V` and `d • s₀ = dg₁ ∧ ⋯ ∧ dgₙ ≠ 0`. For a prime divisor `E` of `Y`
with `φ(η_E) ∈ V` there is a local equation `r` of `K` at `η_E` such that for every nonzero
`m`-canonical form `ω` on `X`,
`ord_E(φ^*ω) = m (ord_E(φ^*d) + ord_E(r)) + ord_E(φ^*(ω / (dg₁ ∧ ⋯ ∧ dgₙ)^{⊗m}))`. -/
theorem ordForm_pullbackRationalPluriForms_eq_of_isDivisorOfHom [IsLocallyNoetherian X]
    [IsLocallyNoetherian Y] {n : ℕ}
    [Stacks.Ample.IsInvertibleModule X (Scheme.Hom.relativeDifferentialForms sX (n : ℤ))]
    [Stacks.Ample.IsInvertibleModule Y
      (Scheme.Hom.relativeDifferentialForms (φ ≫ sX) (n : ℤ))]
    {K : Y.CartierDivisor} (hdiv : IsDivisorOfHom (jacobianSection sX φ n) K)
    (hlineX : letI := MMP.Mori.functionFieldAlgebra sX
      Module.finrank X.functionField (⋀[X.functionField]^n Ω[X.functionField⁄k]) = 1)
    (hlineY : letI := MMP.Mori.functionFieldAlgebra (φ ≫ sX)
      Module.finrank Y.functionField (⋀[Y.functionField]^n Ω[Y.functionField⁄k]) = 1)
    {V : X.Opens} [Nonempty V] {s₀ : Γ(Scheme.Hom.relativeDifferentialForms sX (n : ℤ), V)}
    (hs₀ : IsTrivializingGenerator (Scheme.Hom.relativeDifferentialForms sX (n : ℤ)) V s₀)
    {g : Fin n → Γ(X, V)} {d : Γ(X, V)} (hd : d • s₀ = Stacks.DeRham.FormsGenerators.gen sX V g)
    (hσg : formsOfSections (sZ := sX) V n g ≠ 0)
    (E : MMP.Mori.PrimeDivisor Y) (hη : φ E.genericPoint ∈ V) :
    ∃ (U : Y.Opens) (hηU : E.genericPoint ∈ U) (r : Γ(Y, U)),
      IsLocalEquationAt K E.genericPoint
        (stalkToTotalQuotient E.genericPoint (Y.presheaf.germ U E.genericPoint hηU r)) ∧
      ∀ {m : ℤ} (ω : RationalPluriForms sX n m), ω ≠ 0 →
      ∀ (b : letI := MMP.Mori.functionFieldAlgebra sX
          Module.Basis Unit X.functionField (⋀[X.functionField]^n Ω[X.functionField⁄k])),
        (letI := MMP.Mori.functionFieldAlgebra sX; b () = formsOfSections (sZ := sX) V n g) →
        E.ordForm (pullbackRationalPluriForms sX φ ω) =
          m * (Y.ord (functionFieldMap φ (X.germToFunctionField V d)) E.genericPoint +
            ((Ring.ord (Y.presheaf.stalk E.genericPoint)
              (Y.presheaf.germ U E.genericPoint hηU r)).toNat : ℤ)) +
          Y.ord (functionFieldMap φ ((MMP.Mori.ZTensorPower.basis b m).repr ω ()))
            E.genericPoint := by
  have hη' : E.genericPoint ∈ φ ⁻¹ᵁ V := hη
  obtain ⟨U, hηU, e', r, he', hρ, hrloc, hY⟩ :=
    exists_formsStalkToKaehler_gen_eq_smul sX φ hdiv hs₀ hd hη'
  have hd0 := (ordForm_eq_of_smul_eq_gen hs₀ hd hσg).1
  refine ⟨U, hηU, r, hrloc, fun {m} ω hω b hb => ?_⟩
  let := MMP.Mori.functionFieldAlgebra sX
  let := MMP.Mori.functionFieldAlgebra (φ ≫ sX)
  let := MMP.Mori.functionFieldMapAlgebra φ
  have := MMP.Mori.isScalarTower_functionFieldMap sX φ
  haveI : Nonempty (φ ⁻¹ᵁ V) := ⟨⟨E.genericPoint, hη'⟩⟩
  let := MMP.Mori.stalkAlgebra (φ ≫ sX) E.genericPoint
  have := MMP.Mori.isScalarTower_stalk_functionField (φ ≫ sX) E.genericPoint
  have hρ0 : Y.presheaf.germ U E.genericPoint hηU r ≠ 0 := nonZeroDivisors.ne_zero hρ
  -- the generator of `Ω^n_Y` along `E`
  have hspanY := span_formsStalkToKaehler_eq_top (φ ≫ sX) n hηU he'
  have hntY : Nontrivial (⋀[Y.functionField]^n Ω[Y.functionField⁄k]) :=
    Module.nontrivial_of_finrank_pos (R := Y.functionField) (by rw [hlineY]; exact one_pos)
  have hτ0 := MMP.Mori.topFormsMap_ne_zero_of_span_eq_top (k := k) (K := Y.functionField) hspanY
  -- the coefficient of the pulled-back generator in that of `Ω^n_Y`
  set cY : Y.functionField := functionFieldMap φ (X.germToFunctionField V d) *
    algebraMap (Y.presheaf.stalk E.genericPoint) Y.functionField
      (Y.presheaf.germ U E.genericPoint hηU r) with hcY
  have hρ0' : algebraMap (Y.presheaf.stalk E.genericPoint) Y.functionField
      (Y.presheaf.germ U E.genericPoint hηU r) ≠ 0 :=
    (map_ne_zero_iff _ (IsFractionRing.injective _ _)).mpr hρ0
  have hcY0 : cY ≠ 0 := mul_ne_zero ((map_ne_zero _).mpr hd0) hρ0'
  have hδ : algebraMap (Y.presheaf.stalk E.genericPoint) Y.functionField
      (φ.stalkMap E.genericPoint (X.presheaf.germ V (φ E.genericPoint) hη d)) =
      functionFieldMap φ (X.germToFunctionField V d) := by
    rw [← MMP.Mori.functionFieldMap_algebraMap_stalk φ E.genericPoint,
      Scheme.algebraMap_germ_eq_germToFunctionField]
  have hrel : MMP.Mori.topFormsMap k X.functionField Y.functionField n
      (formsOfSections (sZ := sX) V n g) =
      cY • MMP.Mori.topFormsMap k (Y.presheaf.stalk E.genericPoint) Y.functionField n
        (formsStalkToKaehler (φ ≫ sX) n E.genericPoint
          (TopCat.Presheaf.germ ((Scheme.Hom.relativeDifferentials (φ ≫ sX)).exteriorAlgebra.piece
            (n : ℤ)).val.presheaf U E.genericPoint hηU e')) := by
    rw [topFormsMap_formsOfSections g, ← topFormsMap_formsStalkToKaehler_gen (sZ := φ ≫ sX) n hη'
      (fun i => φ.app V (g i)), hY, map_smul, ← algebraMap_smul Y.functionField, map_mul,
      hcY, hδ]
  have hspanX := (finrank_eq_one_iff_of_nonzero _ hσg).mp hlineX
  have huσ : MMP.Mori.topFormsMap k X.functionField Y.functionField n
      (formsOfSections (sZ := sX) V n g) ≠ 0 := by
    rw [hrel]
    exact smul_ne_zero hcY0 hτ0
  have hspanu := (finrank_eq_one_iff_of_nonzero _ huσ).mp hlineY
  have hgen : MMP.Mori.IsPullbackGenerator Y.functionField (formsOfSections (sZ := sX) V n g) :=
    ⟨hspanX, hspanu, huσ⟩
  obtain rfl : b = MMP.Mori.basisOfSpanSingleton hspanX hσg :=
    Module.Basis.eq_of_apply_eq (fun _ => by rw [hb]; simp)
  have hh0 := MMP.Mori.repr_ne_zero_of_ne_zero (MMP.Mori.basisOfSpanSingleton hspanX hσg)
    (m := m) hω
  set bu := MMP.Mori.basisOfSpanSingleton hspanu huσ with hbu
  have hP : pullbackRationalPluriForms sX φ ω =
      algebraMap X.functionField Y.functionField
        ((MMP.Mori.ZTensorPower.basis (MMP.Mori.basisOfSpanSingleton hspanX hσg) m).repr ω ()) •
        MMP.Mori.ZTensorPower.basis bu m () :=
    (MMP.Mori.pullbackForms_eq hgen m ω).trans rfl
  have hPne : pullbackRationalPluriForms sX φ ω ≠ 0 := by
    rw [hP]
    exact smul_ne_zero ((map_ne_zero _).mpr hh0) ((MMP.Mori.ZTensorPower.basis bu m).ne_zero ())
  have hrepr : (MMP.Mori.ZTensorPower.basis bu m).repr (pullbackRationalPluriForms sX φ ω) () =
      functionFieldMap φ
        ((MMP.Mori.ZTensorPower.basis (MMP.Mori.basisOfSpanSingleton hspanX hσg) m).repr
          ω ()) := by
    rw [hP, LinearEquiv.map_smul, Module.Basis.repr_self, Finsupp.smul_apply,
      Finsupp.single_eq_same, smul_eq_mul, mul_one]
    rfl
  rw [ordForm_eq_add_ord E (pullbackRationalPluriForms sX φ ω) hPne hspanY hτ0 bu cY hcY0
      (by rw [hbu, MMP.Mori.basisOfSpanSingleton_apply]; exact hrel),
    hrepr, hcY, Scheme.ord_mul ((map_ne_zero _).mpr hd0) hρ0',
    Scheme.ord_algebraMap_stalk E.coheight_genericPoint hρ0]

end Jacobian

section Unit

variable {X : Scheme.{u}}

/-- **A fraction is determined up to a unit by its orders.** On a locally Noetherian integral
scheme, let `a, b` be nonzero elements of a factorial local ring `𝒪_{X,x}` and `ψ` a nonzero
rational function whose order along every prime divisor through `x` is that of `a / b`. Then
`a w = ψ b` in `k(X)` for a unit `w` of `𝒪_{X,x}`. -/
theorem exists_unit_mul_eq_mul_of_forall_ord_eq [IsIntegral X] [IsLocallyNoetherian X] (x : X)
    [UniqueFactorizationMonoid (X.presheaf.stalk x)]
    {a b : X.presheaf.stalk x} (ha : a ≠ 0) (hb : b ≠ 0) {ψ : X.functionField} (hψ : ψ ≠ 0)
    (h : ∀ (y : X) (hy : y ⤳ x), Order.coheight y = 1 →
      ((Ring.ord (X.presheaf.stalk y) (X.presheaf.stalkSpecializes hy a)).toNat : ℤ) -
        (Ring.ord (X.presheaf.stalk y) (X.presheaf.stalkSpecializes hy b)).toNat =
          X.ord ψ y) :
    ∃ w : (X.presheaf.stalk x)ˣ,
      algebraMap (X.presheaf.stalk x) X.functionField a *
        algebraMap (X.presheaf.stalk x) X.functionField (w : X.presheaf.stalk x) =
      ψ * algebraMap (X.presheaf.stalk x) X.functionField b := by
  obtain ⟨c, d, hd, hcd⟩ := IsFractionRing.div_surjective (A := X.presheaf.stalk x) ψ
  have hd0 : d ≠ 0 := nonZeroDivisors.ne_zero hd
  have hinj : Function.Injective (algebraMap (X.presheaf.stalk x) X.functionField) :=
    IsFractionRing.injective _ _
  have hc0 : c ≠ 0 := by
    rintro rfl
    rw [map_zero, zero_div] at hcd
    exact hψ hcd.symm
  have hass : Associated (a * d) (b * c) := by
    refine associated_of_forall_ord_stalkSpecializes_eq x (mul_ne_zero ha hd0)
      (mul_ne_zero hb hc0) fun y hy hy1 => ?_
    have hsa := stalkSpecializes_ne_zero hy ha
    have hsb := stalkSpecializes_ne_zero hy hb
    have hsc := stalkSpecializes_ne_zero hy hc0
    have hsd := stalkSpecializes_ne_zero hy hd0
    rcases Order.le_one_iff.mp hy1 with h0 | h1
    · have : Ring.KrullDimLE 0 (X.presheaf.stalk y) :=
        krullDimLE_of_coheight_le (by rw [h0]; rfl)
      have : IsArtinianRing (X.presheaf.stalk y) := isArtinianRing_iff_krullDimLE_zero.2 this
      rw [map_mul, map_mul, Ring.ord_of_isUnit (IsArtinianRing.isUnit_of_mem_nonZeroDivisors
          (mem_nonZeroDivisors_of_ne_zero (mul_ne_zero hsa hsd))),
        Ring.ord_of_isUnit (IsArtinianRing.isUnit_of_mem_nonZeroDivisors
          (mem_nonZeroDivisors_of_ne_zero (mul_ne_zero hsb hsc)))]
    · have hh := h y hy h1
      have : Ring.KrullDimLE 1 (X.presheaf.stalk y) := krullDimLE_of_coheight_le h1.le
      have hc' : algebraMap (X.presheaf.stalk x) X.functionField c ≠ 0 :=
        (map_ne_zero_iff _ hinj).mpr hc0
      have hd' : algebraMap (X.presheaf.stalk x) X.functionField d ≠ 0 :=
        (map_ne_zero_iff _ hinj).mpr hd0
      have e1 : X.ord ψ y = X.ord (algebraMap (X.presheaf.stalk x) X.functionField c) y -
          X.ord (algebraMap (X.presheaf.stalk x) X.functionField d) y := by
        rw [← hcd, div_eq_mul_inv, ← zpow_neg_one, Scheme.ord_mul hc' (zpow_ne_zero _ hd'),
          MMP.Mori.ord_zpow _ hd']
        ring
      rw [← MMP.Mori.algebraMap_stalkSpecializes hy c, ← MMP.Mori.algebraMap_stalkSpecializes hy d,
        Scheme.ord_algebraMap_stalk h1 hsc, Scheme.ord_algebraMap_stalk h1 hsd] at e1
      rw [e1] at hh
      have hnat : (Ring.ord (X.presheaf.stalk y) (X.presheaf.stalkSpecializes hy a)).toNat +
          (Ring.ord (X.presheaf.stalk y) (X.presheaf.stalkSpecializes hy d)).toNat =
          (Ring.ord (X.presheaf.stalk y) (X.presheaf.stalkSpecializes hy b)).toNat +
          (Ring.ord (X.presheaf.stalk y) (X.presheaf.stalkSpecializes hy c)).toNat := by
        omega
      have hna := mem_nonZeroDivisors_of_ne_zero hsa
      have hnb := mem_nonZeroDivisors_of_ne_zero hsb
      have hnc := mem_nonZeroDivisors_of_ne_zero hsc
      have hnd := mem_nonZeroDivisors_of_ne_zero hsd
      rw [map_mul, map_mul, Ring.ord_mul _ hnd, Ring.ord_mul _ hnc,
        ← ENat.natCast_toNat (Ring.ord_ne_top hna), ← ENat.natCast_toNat (Ring.ord_ne_top hnb),
        ← ENat.natCast_toNat (Ring.ord_ne_top hnc), ← ENat.natCast_toNat (Ring.ord_ne_top hnd)]
      exact_mod_cast hnat
  obtain ⟨u, hu⟩ := hass
  refine ⟨u, ?_⟩
  have hu' := congrArg (algebraMap (X.presheaf.stalk x) X.functionField) hu
  rw [map_mul, map_mul, map_mul] at hu'
  have hd' : algebraMap (X.presheaf.stalk x) X.functionField d ≠ 0 :=
    (map_ne_zero_iff _ hinj).mpr hd0
  rw [← hcd]
  field_simp
  linear_combination hu'

end Unit

end MMP.Intersection
