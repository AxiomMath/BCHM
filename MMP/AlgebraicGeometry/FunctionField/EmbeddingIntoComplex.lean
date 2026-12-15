module
public import Mathlib.AlgebraicGeometry.FunctionField
public import Mathlib.AlgebraicGeometry.Morphisms.FiniteType
public import Mathlib.Analysis.Complex.Polynomial.Basic
public import Mathlib.Combinatorics.Quiver.ReflQuiver
public import Mathlib.FieldTheory.IsAlgClosed.Classification
public import Mathlib.RingTheory.Flat.TorsionFree
public import Mathlib.RingTheory.Henselian
public import Mathlib.Algebra.MvPolynomial.Cardinal
public import Mathlib.RingTheory.Algebraic.Cardinality
public import Mathlib.RingTheory.Localization.Cardinality
public import Mathlib.RingTheory.RegularLocalRing.Defs
public import Mathlib.RingTheory.SimpleRing.Principal
public import MMP.Attr

/-!
# Embedding an algebraic extension of a complex function field into $\mathbb{C}$

Let $U$ be an integral scheme locally of finite type over $\mathbb{C}$, and let $K'$ be an
algebraic field extension of the function field of $U$. Then there is a field embedding
$\iota : K' \to \mathbb{C}$ such that $\mathbb{C}$ is algebraic over $\iota(K')$.

The function field of $U$ is the fraction field of a finitely generated $\mathbb{C}$-algebra, so
an algebraic closure of $K'$ is an algebraically closed field of characteristic zero with the
cardinality of $\mathbb{C}$. Since uncountable algebraically closed fields of characteristic zero
of equal cardinality are isomorphic, the algebraic closure of $K'$ is isomorphic to $\mathbb{C}$.

## Main results

* `exists_ringHom_complex_isAlgebraic_fieldRange`: an algebraic extension of the function field
  of an integral scheme locally of finite type over $\mathbb{C}$ embeds into $\mathbb{C}$, with
  $\mathbb{C}$ algebraic over the image.
-/

open CategoryTheory AlgebraicGeometry

namespace MMP.Mori

open Cardinal

universe u

/-- The function field of an integral scheme locally of finite type over `ℂ` receives a ring
homomorphism from `ℂ` and has cardinality at most that of `ℂ`. -/
private theorem exists_ringHom_functionField_card_le {U : Scheme.{0}} (sU : U ⟶ Spec (.of ℂ))
    [IsIntegral U] [LocallyOfFiniteType sU] :
    ∃ _ : ℂ →+* U.functionField, #U.functionField ≤ #ℂ := by
  obtain ⟨V, hV⟩ : ∃ V : U.affineOpens, Nonempty (V : U.Opens) := by
    obtain ⟨x⟩ := (inferInstance : Nonempty U)
    obtain ⟨W, hW, hx, -⟩ := exists_isAffineOpen_mem_and_subset (X := U) (U := ⊤) (x := x) trivial
    exact ⟨⟨W, hW⟩, ⟨⟨x, hx⟩⟩⟩
  haveI : Nonempty (V : U.Opens) := hV
  haveI := functionField_isFractionRing_of_isAffineOpen U V V.2
  have hfin := HasRingHomProperty.appLE @LocallyOfFiniteType sU ‹_› ⟨⊤, isAffineOpen_top _⟩ V
    (by simp)
  let g : ℂ →+* Γ(U, V) :=
    (sU.appLE ⊤ V (by simp)).hom.comp (Scheme.ΓSpecIso (.of ℂ)).inv.hom
  have hg : g.FiniteType :=
    hfin.comp (RingHom.FiniteType.of_surjective _
      (ConcreteCategory.bijective_of_isIso (Scheme.ΓSpecIso (.of ℂ)).inv).2)
  refine ⟨(algebraMap Γ(U, V) U.functionField).comp g, ?_⟩
  rw [IsFractionRing.cardinalMk Γ(U, V) U.functionField]
  letI : Algebra ℂ Γ(U, V) := g.toAlgebra
  obtain ⟨n, f, hf⟩ := Algebra.FiniteType.iff_quotient_mvPolynomial''.1 hg
  refine (mk_le_of_surjective hf).trans ?_
  refine MvPolynomial.cardinalMk_le_max.trans (max_le (max_le le_rfl ?_) ?_)
  · simpa using natCast_lt_aleph0.le.trans aleph0_le_continuum
  · simpa using aleph0_le_continuum

/-- An algebraic extension of a field `F` of cardinality at most `#ℂ`, receiving a map from `ℂ`,
embeds in `ℂ` with `ℂ` algebraic over the image (Steinitz's theorem). -/
private theorem exists_ringHom_complex_of_card_le {F : Type} [Field F] {K' : Type u} [Field K']
    [Algebra F K'] [Algebra.IsAlgebraic F K'] (φ : ℂ →+* F) (h : #F ≤ #ℂ) :
    ∃ ι : K' →+* ℂ, Algebra.IsAlgebraic ι.fieldRange ℂ := by
  let AC := AlgebraicClosure K'
  have hF : Algebra.IsAlgebraic F AC := Algebra.IsAlgebraic.trans (R := F) (S := K') (A := AC)
  have hup : lift.{0} #AC ≤ lift.{u} #ℂ := by
    have := Algebra.IsAlgebraic.lift_cardinalMk_le_max F AC
    refine this.trans (max_le ?_ ?_)
    · exact lift_le.{u, 0}.2 h
    · exact aleph0_le_lift.2 (by simpa using aleph0_le_continuum)
  let ψ : ℂ →+* AC := (algebraMap K' AC).comp ((algebraMap F K').comp φ)
  have hlow : lift.{u} #ℂ ≤ lift.{0} #AC :=
    lift_mk_le_lift_mk_of_injective (f := ψ) ψ.injective
  have heq : lift.{0} #AC = lift.{u} #ℂ := le_antisymm hup hlow
  have hlt : ℵ₀ < #AC := by
    have h1 : ℵ₀ < lift.{u} #ℂ := by
      rw [mk_complex, lift_continuum]
      exact aleph0_lt_continuum
    have h2 : ℵ₀ < lift.{0} #AC := heq ▸ h1
    simpa using h2
  have hchar : CharZero AC := charZero_of_injective_ringHom ψ.injective
  obtain ⟨σ⟩ := IsAlgClosed.ringEquiv_of_equiv_of_charZero (K := AC) (L := ℂ) hlt
    (lift_mk_eq'.1 heq)
  let ι : K' →+* ℂ := σ.toRingHom.comp (algebraMap K' AC)
  refine ⟨ι, ?_⟩
  letI : Algebra K' ℂ := ι.toAlgebra
  letI : Algebra K' ι.fieldRange := ι.rangeRestrict.toAlgebra
  haveI : IsScalarTower K' ι.fieldRange ℂ := IsScalarTower.of_algebraMap_eq (fun _ => rfl)
  haveI : Algebra.IsAlgebraic K' ℂ := by
    let e : AC ≃ₐ[K'] ℂ := AlgEquiv.ofRingEquiv (f := σ) (fun _ => rfl)
    exact e.isAlgebraic
  exact Algebra.IsAlgebraic.tower_top (K := K') ι.fieldRange

/-- An algebraic extension `K'` of the function field of an integral scheme `U` locally of finite
type over `ℂ` admits a field embedding `ι : K' →+* ℂ` over whose image `ℂ` is algebraic. -/
@[mmp "lem_bfd_closure_cardinality"]
public theorem exists_ringHom_complex_isAlgebraic_fieldRange {U : Scheme.{0}}
    (sU : U ⟶ Spec (.of ℂ)) [IsIntegral U] [LocallyOfFiniteType sU] (K' : Type*) [Field K']
    [Algebra U.functionField K'] [Algebra.IsAlgebraic U.functionField K'] :
    ∃ ι : K' →+* ℂ, Algebra.IsAlgebraic ι.fieldRange ℂ := by
  obtain ⟨φ, h⟩ := exists_ringHom_functionField_card_le sU
  exact exists_ringHom_complex_of_card_le φ h

end MMP.Mori
